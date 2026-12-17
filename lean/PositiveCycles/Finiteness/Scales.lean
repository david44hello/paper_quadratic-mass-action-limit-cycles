/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.RatioLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Scale-independent form of the ratio at either end -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {t : ℝ}

theorem X_side (ha : a ≠ 0) (t : ℝ) : 0 < a*X a t := by
  unfold X
  rw [← mul_assoc]
  exact mul_pos (mul_self_pos.mpr ha) (exp_pos _)

theorem X_ne (ha : a ≠ 0) (t : ℝ) : X a t ≠ 0 := right_ne_zero_of_mul (X_side ha t).ne'

theorem X_deriv (a t : ℝ) : HasDerivAt (X a) (X a t) t := (hasDerivAt_exp t).const_mul a

theorem G_deriv (f : Field) (ha : a ≠ 0) (t : ℝ) : HasDerivAt (G f a) (V f a t) t := by
  have he := (potential_deriv f (X_side ha t)).comp t (X_deriv a t)
  rw [force,div_mul_cancel₀ _ (X_ne ha t)] at he
  exact he

theorem F_deriv (hf : Canonical f p q) (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun w => primitive f (X a w)) (D f a t) t := by
  have he := (primitive_deriv hf (X_ne ha t)).comp t (X_deriv a t)
  rw [damp,div_mul_cancel₀ _ (X_ne ha t)] at he
  exact he

theorem weight_deriv (f : Field) (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun w => H f (X a w)) ((-f.Q.yy-1)*H f (X a t)) t := by
  have he := (H_deriv f (X_ne ha t)).comp t (X_deriv a t)
  rw [div_mul_cancel₀ _ (X_ne ha t)] at he
  exact he

theorem scale_deriv (f : Field) (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun w => (X a w)^2*H f (X a w)) ((1-f.Q.yy)*((X a t)^2*H f (X a t))) t := by
  convert! ((X_deriv a t).pow 2).mul (weight_deriv f ha t) using 1
  norm_num
  ring

theorem ends {Z : ℝ → ℝ} {v d c : ℝ} {b : Filter ℝ} (hz : ∀ t, 0 < Z t)
    (hZ : Tendsto Z b atTop) (hc : 0 < c) (hv : v ≠ 0)
    (hg : Tendsto (fun t => 2*G f a t / (Z t)^2) b (𝓝 c))
    (h₁ : Tendsto (fun t => D f a t / Z t) b (𝓝 d))
    (h₂ : Tendsto (fun t => V f a t / (Z t)^2) b (𝓝 v)) :
    Tendsto (U f a) b atTop ∧ Tendsto (slopeAt f a) b (𝓝 (-d * √c / v)) := by
  have hr : Tendsto (fun t => U f a t/Z t) b (𝓝 (√c)) := by
    refine hg.sqrt.congr ?_
    intro t
    rw [sqrt_div' _ (sq_nonneg (Z t)),sqrt_sq (hz t).le]
    rfl
  constructor
  · refine (hr.pos_mul_atTop (sqrt_pos.mpr hc) hZ).congr ?_
    intro t
    exact div_mul_cancel₀ _ (hz t).ne'
  refine ((h₁.neg.mul hr).div h₂ hv).congr ?_
  intro t
  have ht := (hz t).ne'
  simp only [slopeAt,Pi.div_apply]
  rw [← neg_div,div_mul_div_comm,← sq]
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 ht) _ _

theorem normalized {b : Filter ℝ} {Z : ℝ → ℝ} {v r : ℝ}
    (h : Tendsto (fun t => V f a t / (Z t)^2) b (𝓝 v)) :
    Tendsto (fun t => 2*V f a t / (2*r*(Z t)^2)) b (𝓝 (v/r)) := by
  refine (h.div_const r).congr ?_
  intro t
  rw [mul_assoc 2 r, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end PositiveCycles.Profiles
