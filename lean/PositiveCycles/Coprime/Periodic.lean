/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coprime.Definitions
public import PositiveCycles.ReverseChart
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Fixed sign and an invertible clock on periodic images -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coprime

open Examples

variable {f g : Field} {γ : ℝ → Point} {T : ℝ} {S : Orbit}
variable {w : Point → ℝ}

theorem neighborhood (h : Scaled f g w) (hs : PeriodicOrbit f S) :
    ∃ V : Orbit, IsOpen V ∧ S ⊆ V ∧ FixedSign w V := by
  have hn (z) (hz : z ∈ S) : w z ≠ 0 := by
    intro he
    exact hs.regular hz (by rw [h.2,he,zero_smul])
  have hc : IsPreconnected S := by
    obtain ⟨γ,_,hγ,rfl⟩ := hs
    exact isPreconnected_range hγ.continuous
  by_cases hu : ∀ z ∈ S, 0 < w z
  · exact ⟨{z | 0 < w z},isOpen_lt continuous_const h.1,fun z hz => hu z hz,
      Or.inl (fun _ hz => hz)⟩
  push Not at hu
  obtain ⟨x,hx,hu⟩ := hu
  refine ⟨{z | w z < 0},isOpen_lt h.1 continuous_const,?_,Or.inr (fun _ hz => hz)⟩
  intro y hy
  change w y < 0
  by_contra! hp
  obtain ⟨z,hz,he⟩ := hc.intermediate_value hx hy h.1.continuousOn (mem_Icc.mpr ⟨hu,hp⟩)
  exact hn z hz he

theorem transfer (h : PeriodicOrbit g S) (hc : ContinuousOn w S)
    (hp : ∀ z ∈ S, 0 < w z) (he : ∀ z ∈ S, f.eval z = w z • g.eval z) :
    PeriodicOrbit f S := by
  obtain ⟨γ,T,hγ,rfl⟩ := h
  have hw : Continuous (w ∘ γ) := hc.comp_continuous hγ.continuous (fun t => mem_range_self t)
  obtain ⟨P,hP,e,he'⟩ := Cherkas.time_change hγ.1 hw (fun t => hp _ (mem_range_self t))
    (hγ.2.1.comp w)
  refine ⟨γ ∘ e,P,⟨hP,?_,?_,?_⟩,?_⟩
  · intro t
    simp only [Function.comp_apply,(he' t).1,hγ.2.1 _]
  · intro t
    rw [Function.comp_apply,he _ (mem_range_self _)]
    exact (hγ.2.2.1 (e t)).scomp t (he' t).2
  · obtain ⟨s,t,hst⟩ := hγ.2.2.2
    exact ⟨e.symm s,e.symm t,by simpa using hst⟩
  · rw [range_comp,e.surjective.range_eq,image_univ]

theorem positive_iff (h : Scaled f g w) (hs : ∀ z ∈ S, 0 < w z) :
    PeriodicOrbit f S ↔ PeriodicOrbit g S := by
  refine ⟨fun hp => transfer (w := fun z => (w z)⁻¹) hp
    (h.1.continuousOn.inv₀ (fun z hz => (hs z hz).ne')) (fun z hz => inv_pos.mpr (hs z hz)) ?_,
    fun hp => transfer hp h.1.continuousOn hs (fun z _ => h.2 z)⟩
  intro z hz
  rw [h.2,inv_smul_smul₀ (hs z hz).ne']

theorem periodic_iff (h : Scaled f g w) (hs : FixedSign w S) :
    PeriodicOrbit f S ↔ PeriodicOrbit g S := by
  rcases hs with hp|hn
  · exact positive_iff h hp
  have h' : Scaled f (reverseField g) (fun z => -w z) := by
    refine ⟨h.1.neg,fun z => ?_⟩
    rw [reverse_eval,neg_smul,smul_neg,neg_neg,h.2]
  exact (positive_iff h' (fun z hz => neg_pos.mpr (hn z hz))).trans Charts.periodic_reverse

end Coprime
end PositiveCycles
