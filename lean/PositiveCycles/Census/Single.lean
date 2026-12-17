/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Realize
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A regular class with no singular equilibrium has at most one positive equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

theorem enumerate {d : Diagram} (hd : Valid d) : ∃ I : Indices, Enumerates d I := by
  have h : Fintype.card ↥(active d) = 4 := by simpa using hd.1
  let e := (Fintype.equivFinOfCardEq h).symm
  refine ⟨Subtype.val ∘ e,Subtype.val_injective.comp e.injective,?_⟩
  ext i
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (e j).property
  intro hi
  exact ⟨e.symm ⟨i,hi⟩,Finset.mem_univ _,by simp⟩

variable {c : Set (Set Field)} {f : Field} {z w : Point}

theorem single (hc : c ∈ Population) (hr : Regular c) (hs : ¬ Singular c)
    (hf : f ∈ Fields c) : {z | PosEq f z}.Subsingleton := by
  obtain ⟨d,hd,rfl⟩ := hc
  obtain ⟨I,e⟩ := enumerate hd.1
  intro z hz w hw
  by_contra hne
  obtain ⟨g,hg,p,q,hp,hq,hpq,_⟩ := pair_cases hf hz hw hne
  obtain ⟨u,v,hu,hv,_,_,_,t,ht,he⟩ := e.interpolate hr hg hp hq hpq
  exact hs (e.singular_iff.mpr ⟨_,Table.blend_good hu hv (Ioo_subset_Icc_self ht),he⟩)

def Table.Crosses (d : Table) := ∀ q r, d.Good q → d.Good r →
  (¬ ∃ k : ℝ, 0 < k ∧ r = k • q) → ∀ t ∈ Ioo (0:ℝ) 1, d.Q (blend q r t) = 0 → d.Q q * d.Q r < 0

theorem opposite_of_crosses {d : Diagram} {I : Indices} (e : Enumerates d I)
    (hr : Regular (Class d)) (ha : (table d I).Crosses)
    (hf : f ∈ Fields (Class d)) (hz : PosEq f z) (hw : PosEq f w) (hne : z ≠ w) :
    f.det z * f.det w < 0 := by
  obtain ⟨g,hg,p,q,hp,hq,hpq,h₁,h₂⟩ := pair_cases hf hz hw hne
  obtain ⟨u,v,hu,hv,hu',hv',hn,t,ht,he⟩ := e.interpolate hr hg hp hq hpq
  have h := ha u v hu hv hn t ht he
  rw [hu',hv',h₁,h₂,mul_mul_mul_comm] at h
  exact neg_of_mul_neg_right h (mul_pos (mul_pos hp.1.1 hp.1.2) (mul_pos hq.1.1 hq.1.2)).le

end Census
end PositiveCycles
