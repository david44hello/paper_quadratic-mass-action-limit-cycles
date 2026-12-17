/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.OrbitFacts
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # The least positive return on a nonconstant orbit -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace ChordZero

open Set Filter Topology

variable {G : Field} {γ : ℝ → Point} {T : ℝ}

theorem equal_shift (h : PeriodicSolution G γ T) {s t : ℝ} (he : γ (t+s) = γ t) :
    Function.Periodic γ s := by
  let η := fun u => γ (u+s)
  have hr : range η = range γ := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact mem_range_self (u+s)
    · rintro ⟨u,rfl⟩
      exact ⟨u-s,by simp [η]⟩
  have hc : IsCompact (range η) := hr ▸ h.compact
  have hh : η = γ := unique_compact_solution hc h.compact
    (fun u => (h.2.2.1 (u+s)).comp_add_const u s) h.2.2.1 (s := t) he
  exact fun u => congrFun hh u

theorem least_period (h : PeriodicSolution G γ T) :
    ∃ P, PeriodicSolution G γ P ∧ ∀ s ∈ Ioo 0 P, ∀ t, γ (t+s) ≠ γ t := by
  have ho : PeriodicOrbit G (range γ) := ⟨γ,T,h,rfl⟩
  have hne := ho.regular (mem_range_self 0)
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), γ s ≠ γ 0 := by
    filter_upwards [(h.2.2.1 0).tendsto_slope_zero_right.eventually
      (compl_singleton_mem_nhds hne)] with s hs
    intro heq
    apply hs
    simp [heq]
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hmin (t : ℝ) (ht : 0 < t) (hr : γ t = γ 0) : ε ≤ t :=
    le_of_not_gt fun hlt => hh ⟨ht,hlt⟩ hr
  have hT : γ T = γ 0 := by simpa using h.2.1 0
  have hk := (isCompact_Icc (a := ε) (b := T)).inter_right
    (isClosed_eq h.continuous (continuous_const (y := γ 0)))
  obtain ⟨P,⟨hp,hr⟩,hl⟩ := hk.exists_isMinOn
    ⟨T,⟨hmin T h.1 hT,le_rfl⟩,hT⟩ continuous_id.continuousOn
  have hp' : 0 < P := hε.trans_le hp.1
  have hper := equal_shift h (s := P) (t := 0) (by rw [zero_add]; exact hr)
  refine ⟨P,⟨hp',hper,h.2.2⟩,?_⟩
  intro s hs t heq
  have hret : γ s = γ 0 := by simpa using equal_shift h heq 0
  exact hs.2.not_ge (hl ⟨⟨hmin s hs.1 hret,hs.2.le.trans hp.2⟩,hret⟩)

end ChordZero

end PositiveCycles.Examples
