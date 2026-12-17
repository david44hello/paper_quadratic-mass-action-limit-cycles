/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Representation
public import PositiveCycles.Census.Rank
import Mathlib.Tactic.FinCases

/-! # An exact mass-action interpretation of the coefficient family -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

open Examples

variable {d : Diagram} {N : Network}

def component (i : Site) (a : Reaction) : ℝ := if src a = source i then a.rate else 0

theorem components (N : Network) (i : Site) :
    coeffAt (massAction N) i = (N.map fun a => component i a • ExampleLinks.vector a).sum := by
  have h (M : Network) (D : Reaction → ℝ) :
      (collect M D).coeffs i = coeff M D (source i).1 (source i).2 := by
    fin_cases i <;> rfl
  simp only [coeffAt,massAction,h]
  induction N with
  | nil => simp [coeff,Prod.mk_zero_zero]
  | cons a N ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    ext <;> simp [coeff,component,src,Prod.ext_iff,ExampleLinks.vector,Reaction.dx,Reaction.dy]
    all_goals split <;> rfl

theorem balance (hn : Represents d N) (r : Site → ℝ)
    (hr : ∀ a ∈ N, r (slot a) = a.rate) (i : Site) :
    coeffAt (massAction N) i = r i • column d i := by
  let u := fun j => if j = i then r j else 0
  have hu : ∀ a ∈ N, u (slot a) = component i a := by
    intro a ha
    simp only [u,component,(hn.info ha).2.2.1,source_injective.eq_iff,hr _ ha]
  rw [components,weighted hn _ u hu,Finset.sum_eq_single i
    (fun j _ hj => by simp [u,hj]) (by simp)]
  simp [u]

theorem field_ext {f g : Field} (h : ∀ i, coeffAt f i = coeffAt g i) : f = g := by
  have h₀ (f : Field) : fieldOf (coeffAt f) = f := by
    rcases f with ⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩⟩
    rfl
  exact (h₀ f).symm.trans ((congrArg fieldOf (funext h)).trans (h₀ g))

theorem member (hn : Represents d N) : massAction N ∈ Family d := by
  obtain ⟨r,hp,he⟩ := hn.rates (k := Reaction.rate) (fun _ h => (hn.info h).1)
  exact ⟨r,hp,balance hn r he⟩

theorem family_eq (_hd : Valid d) : Family d = massAction '' {N | Represents d N} := by
  ext f
  constructor
  · rintro ⟨r,hr,hf⟩
    have hn := represents d hr
    refine ⟨_,hn,field_ext (fun i => (balance hn r ?_ i).trans (hf i).symm)⟩
    intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    rw [slot_eq (a := arrow d r j) (i := j) rfl]
    rfl
  rintro ⟨N,hN,rfl⟩
  exact member hN

end Census
end PositiveCycles
