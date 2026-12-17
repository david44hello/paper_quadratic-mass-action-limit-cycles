/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.FocusSpeed
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Continuity of the derivative at the focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

theorem first_limit (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    Tendsto (fun t => V f z.1 t / t) (𝓝[≠] 0) (𝓝 (normSlope f z.1)) := by
  have he := (V_deriv hf hz).tendsto_slope_zero
  simpa only [zero_add,V_zero hf hz,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]
    using he

theorem second_limit (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    Tendsto (fun t => 2*G f z.1 t / t^2) (𝓝[≠] 0) (𝓝 (normSlope f z.1)) := by
  have hn := (at_axis hf hz).1
  have h₁ (t : ℝ) := (G_deriv f hn t).const_mul 2
  have h₂ (t : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  refine HasDerivAt.lhopital_zero_nhdsNE
    (Eventually.of_forall h₁) (Eventually.of_forall h₂) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    exact mul_ne_zero two_ne_zero ht
  · simpa using (h₁ 0).continuousAt.continuousWithinAt
      (s := ({0}ᶜ : Set ℝ)) |>.tendsto
  · simpa using (h₂ 0).continuousAt.continuousWithinAt
      (s := ({0}ᶜ : Set ℝ)) |>.tendsto
  exact (first_limit hf hz).congr (fun t => (mul_div_mul_left _ _ two_ne_zero).symm)

theorem third_limit (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    Tendsto (fun t => signed f z.1 t / t) (𝓝[≠] 0) (𝓝 (√(normSlope f z.1))) := by
  refine (second_limit hf hz).sqrt.congr ?_
  intro t
  rw [sqrt_div' _ (sq_nonneg t), sqrt_sq_eq_abs,signed]
  change U f z.1 t / |t| = _
  by_cases h : t < 0
  · rw [ite_eq_left h,abs_of_neg h,div_neg,neg_div]
  rw [ite_eq_right h,abs_of_nonneg (le_of_not_gt h)]

theorem deriv_zero (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    HasDerivAt (signed f z.1) (speed f z.1 0) 0 := by
  rw [speed,ite_eq_left rfl,hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add,signed_zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]
    using third_limit hf hz

theorem continuous_zero (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (ho : Occupied f z) : ContinuousAt (speed f z.1) 0 := by
  have hn := norm_pos hf hz ho
  have hs := (sqrt_pos.mpr hn).ne'
  have he : normSlope f z.1 / √(normSlope f z.1) = √(normSlope f z.1) :=
    (div_eq_iff hs).mpr (mul_self_sqrt hn.le).symm
  have hl := (first_limit hf hz).div (third_limit hf hz) hs
  rw [he] at hl
  rw [continuousAt_iff_punctured_nhds]
  rw [show speed f z.1 0 = √(normSlope f z.1) by simp [speed]]
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Pi.div_apply,speed,ite_eq_right ht]
  exact div_div_div_cancel_right₀ ht _ _

end PositiveCycles.Profiles
