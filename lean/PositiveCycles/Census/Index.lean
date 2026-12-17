/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Power
import Mathlib.Tactic.Ring

/-! # Restricting fluxes to the four active sites in any order -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

abbrev Indices := Fin 4 → Site

structure Enumerates (d : Diagram) (I : Indices) : Prop where
  inj : Function.Injective I
  image : Finset.univ.image I = active d

def table (d : Diagram) (I : Indices) : Table :=
  ⟨column d ∘ I,X ∘ I,Y ∘ I⟩

def atRates (d : Diagram) (k : Site → ℝ) : Field :=
  fieldOf (fun i => k i • column d i)

def flow (I : Indices) (k : Site → ℝ) (z : Point) : Flux :=
  fun i => k (I i) * power z (I i)

variable {d : Diagram} {I : Indices} {k : Site → ℝ} {f : Field} {z : Point}

theorem atRates_mem (d : Diagram) (hk : ∀ i, 0 < k i) : atRates d k ∈ Family d :=
  ⟨k,hk,at_field _⟩

theorem write_rates (hf : f ∈ Family d) : ∃ k : Site → ℝ, (∀ i, 0 < k i) ∧ f = atRates d k := by
  obtain ⟨k,hk,h⟩ := hf
  exact ⟨k,hk,field_ext fun i => (h i).trans (at_field (fun j => k j • column d j) i).symm⟩

namespace Enumerates

variable (e : Enumerates d I)
include e

theorem restrict (u : Site → ℝ) :
    (table d I).act (u ∘ I) = ∑ i, u i • column d i := by
  have h : ∑ i ∈ active d, u i • column d i = ∑ i, u i • column d i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [inactive hi])
  rw [← h,← e.image,Finset.sum_image e.inj.injOn]
  rfl

theorem extend {q : Flux} (hp : Bright q) :
    ∃ r : Site → ℝ, (∀ i, 0 < r i) ∧ r ∘ I = q := by
  refine ⟨q ∘ Function.invFun I,fun i => hp _,?_⟩
  funext i
  exact congrArg q (Function.leftInverse_invFun e.inj i)

theorem kernel : Kernel d ↔ ∃ q, (table d I).Good q := by
  constructor
  · rintro ⟨k,hk,he⟩
    exact ⟨k ∘ I,fun _ => hk _,(e.restrict _).trans he⟩
  rintro ⟨q,hp,he⟩
  obtain ⟨k,hk,rfl⟩ := e.extend hp
  exact ⟨k,hk,(e.restrict _).symm.trans he⟩

theorem action (k u : Site → ℝ) :
    (table d I).act ((k*u) ∘ I) = expand (atRates d k) u := by
  rw [e.restrict,expand]
  apply Finset.sum_congr rfl
  intro i _
  rw [atRates,at_field,Pi.mul_apply,smul_smul,mul_comm]

theorem value (k : Site → ℝ) (z : Point) :
    (table d I).act (flow I k z) = (atRates d k).eval z :=
  (e.action k (power z)).trans (expanded _ _)

theorem determinant (k : Site → ℝ) (z : Point) :
    (table d I).Q (flow I k z) = z.1*z.2*(atRates d k).det z := by
  have hh (u : Site → ℝ) :
      (table d I).act (flow I k z * (u ∘ I)) = expand (atRates d k) (power z * u) := by
    rw [← e.action]
    congr 1
    funext i
    simp only [flow,Pi.mul_apply,Function.comp_apply,mul_assoc]
  exact (congrArg₂ cross (hh X) (hh Y)).trans (jacobian _ _)

theorem good (hk : ∀ i, 0 < k i) (hz : PosEq (atRates d k) z) : (table d I).Good (flow I k z) :=
  ⟨fun _ => mul_pos (hk _) (power_pos hz.1 _),(e.value k z).trans hz.2⟩

theorem realize {q : Flux} (hq : (table d I).Good q) :
    ∃ f ∈ Family d, PosEq f (1,1) ∧ f.det (1,1) = (table d I).Q q := by
  obtain ⟨k,hk,rfl⟩ := e.extend hq.1
  have hu : flow I k (1,1) = k ∘ I := by funext i; simp [flow,power_one]
  have hf := e.value k (1,1)
  have hd := e.determinant k (1,1)
  rw [hu,hq.2] at hf
  rw [hu,one_mul,one_mul] at hd
  exact ⟨_,atRates_mem _ hk,⟨⟨one_pos,one_pos⟩,hf.symm⟩,hd.symm⟩

end Enumerates

end Census
end PositiveCycles
