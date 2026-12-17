/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Crossing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Existence and uniqueness of the first full turn -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Turn

open Set

variable {f : Point → Point} {ω : Point → ℝ} {S : Set Point} {T : ℝ}

theorem long_enough (hS : IsCompact S) (hne : S.Nonempty) (ho : ContinuousOn ω S)
    (hp : ∀ z ∈ S, 0 < ω z) :
    ∃ T > (0:ℝ), ∀ L : Family f ω S T, ∀ z ∈ S,
      (∃ t ∈ Icc 0 T, angle ω (L.flow z) T t = 2*Real.pi) ∧
        InjOn (angle ω (L.flow z) T) (Icc 0 T) := by
  obtain ⟨w,hw,hm⟩ := hS.exists_isMinOn hne ho
  let T := 2*Real.pi/ω w
  have hω := hp w hw
  have hT : 0 < T := div_pos (by positivity) hω
  refine ⟨T,hT,fun L z hz => ?_⟩
  have hd := (L.segment z hz).angle_deriv ho (L.stays z hz)
  have hc : ContinuousOn (angle ω (L.flow z) T) (Icc 0 T) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ interior (Icc 0 T)) : ω w ≤ deriv (angle ω (L.flow z) T) t := by
    rw [(hd t (interior_subset ht)).deriv]
    exact hm (L.stays z hz (interior_subset ht))
  have hu := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) T) hc (fun t ht => hω.trans_le (hder t ht))
  have hl := (convex_Icc (0:ℝ) T).mul_sub_le_image_sub_of_le_deriv hc
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) hder
    0 (left_mem_Icc.mpr hT.le) T (right_mem_Icc.mpr hT.le) hT.le
  have he : ω w*T = 2*Real.pi := mul_div_cancel₀ _ hω.ne'
  rw [angle_zero,sub_zero,sub_zero,he] at hl
  refine ⟨intermediate_value_Icc hT.le hc ?_,hu.injOn⟩
  rw [angle_zero]
  exact ⟨by positivity,hl⟩

end Turn

end PositiveCycles.Examples
