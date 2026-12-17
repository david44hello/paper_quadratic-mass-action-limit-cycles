/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The endpoint at vanishing abscissa -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

theorem squared {Z : ℝ → ℝ} {t r : ℝ} (h : HasDerivAt Z (r*Z t) t) :
    HasDerivAt (fun w => (Z w)^2) (2*r*(Z t)^2) t := by
  convert! h.pow 2 using 1
  norm_num
  ring

theorem X_to_zero (a : ℝ) : Tendsto (X a) atBot (𝓝 0) := by
  unfold X
  simpa using tendsto_exp_atBot.const_mul a

theorem root_slope_zero (h : 0 < f.Q.yy) :
    -(1+2*f.Q.yy)*√(-f.Q.yy/(-f.Q.yy-1))/(-f.Q.yy) = √(Balance.atZero f) := by
  have hu : 0 < -f.Q.yy/(-f.Q.yy-1) :=
    div_pos_of_neg_of_neg (neg_neg_of_pos h) (by linarith)
  have hh : 0 < 1+f.Q.yy := by linarith
  have hn : -f.Q.yy-1 ≠ 0 := by linarith
  have hp := div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (show 0 < 1+2*f.Q.yy by linarith)) (sqrt_pos.mpr hu))
    (neg_neg_of_pos h)
  rw [← sqrt_sq hp.le]
  congr 1
  rw [div_pow,mul_pow,sq_sqrt hu.le,Balance.atZero]
  field_simp
  ring

theorem zero_end (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1) :
    Tendsto (U f a) atBot atTop ∧
    Tendsto (slopeAt f a) atBot (𝓝 (√(Balance.atZero f))) := by
  let Z := fun t => H f (X a t)
  have h₀ := hf.power.1
  have hn := focus_ne hf ha
  have hz (t) : 0 < Z t := H_pos _ (X_ne hn t)
  have hab : Tendsto (fun t => |X a t|) atBot (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun t => abs_pos.mpr (X_ne hn t))⟩
    simpa using (X_to_zero a).abs
  have hZ : Tendsto Z atBot atTop := (tendsto_rpow_neg_nhdsGT_zero
    (show -f.Q.yy-1 < 0 by linarith)).comp hab
  have h₁ : Tendsto (fun t => D f a t / Z t) atBot (𝓝 (1+2*f.Q.yy)) := by
    have hc : Continuous (W2 f) := by unfold W2; fun_prop
    have he := (hc.tendsto 0).comp (X_to_zero a)
    rw [show W2 f 0 = 1+2*f.Q.yy by unfold W2; ring] at he
    exact he.congr (fun t => (mul_div_cancel_right₀ _ (hz t).ne').symm)
  have h₂ : Tendsto (fun t => V f a t / (Z t)^2) atBot (𝓝 (-f.Q.yy)) := by
    have hc : Continuous (W4 f) := by unfold W4; fun_prop
    have he := (hc.tendsto 0).comp (X_to_zero a)
    rw [show W4 f 0 = -f.Q.yy by unfold W4; ring] at he
    exact he.congr (fun t => (mul_div_cancel_right₀ _ (pow_ne_zero 2 (hz t).ne')).symm)
  have hg := quotient_bot (fun t => (G_deriv f hn t).const_mul 2)
    (fun t => squared (Z := Z) (weight_deriv f hn t))
    (fun t => mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
       (show -f.Q.yy-1 < 0 by linarith)) (sq_pos_of_pos (hz t)))
    (by simpa only [sq] using hZ.atTop_mul_atTop₀ hZ) (normalized (r := -f.Q.yy-1) h₂)
  have he := ends hz hZ (div_pos_of_neg_of_neg (neg_neg_of_pos h₀) (by linarith :
    -f.Q.yy-1 < 0)) (neg_ne_zero.mpr h₀.ne') hg h₁ h₂
  rwa [root_slope_zero h₀] at he

end PositiveCycles.Profiles
