/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.NearEnd
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The endpoint at diverging absolute abscissa -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

def scale (f : Field) (a t : ℝ) := (X a t)^2*H f (X a t)

theorem scale_atTop (hf : Canonical f p q) (ha : a ≠ 0) :
    Tendsto (scale f a) atTop atTop := by
  have hu : Tendsto (fun t => |X a t|) atTop atTop := by
    simp only [X,abs_mul,abs_of_pos (exp_pos _)]
    exact
      tendsto_exp_atTop.const_mul_atTop (abs_pos.mpr ha)
  refine ((tendsto_rpow_atTop (sub_pos.mpr hf.power.2)).comp hu).congr ?_
  intro t
  change |X a t| ^ ((1:ℝ)-f.Q.yy) = _
  have hp := abs_pos.mpr (X_ne ha t)
  rw [show (1:ℝ)-f.Q.yy = 2+(-f.Q.yy-1) by ring,rpow_add hp,rpow_two,sq_abs]
  rfl

theorem inv_atTop (a : ℝ) :
    Tendsto (fun t => (X a t)⁻¹) atTop (𝓝 0) := by
  have he := tendsto_exp_atTop.inv_tendsto_atTop.mul_const a⁻¹
  simpa [X,mul_inv_rev] using he

theorem far_W2 (f : Field) (ha : a ≠ 0) :
    Tendsto (fun t => D f a t / scale f a t) atTop (𝓝 (-f.Q.xy)) := by
  let F (v : ℝ) := -f.Q.xy-f.Q.y*v+(1+2*f.Q.yy)*v^2
  have hc : Continuous F := by unfold F; fun_prop
  have he := (hc.tendsto 0).comp (inv_atTop a)
  rw [show F 0 = -f.Q.xy by unfold F; ring] at he
  refine he.congr ?_
  intro t
  have hn := X_ne ha t
  have hp := (H_pos f hn).ne'
  simp only [Function.comp_apply,D,scale,W2,F]
  field_simp
  ring

theorem far_W4 (f : Field) (ha : a ≠ 0) :
    Tendsto (fun t => V f a t / (scale f a t)^2) atTop (𝓝 (-f.Q.xx)) := by
  let F (v : ℝ) := -f.Q.xx-f.Q.x*v+(f.Q.xy-f.Q.c)*v^2 + f.Q.y*v^3 - f.Q.yy*v^4
  have hc : Continuous F := by unfold F; fun_prop
  have he := (hc.tendsto 0).comp (inv_atTop a)
  rw [show F 0 = -f.Q.xx by unfold F; ring] at he
  refine he.congr ?_
  intro t
  have hn := X_ne ha t
  have hp := (H_pos f hn).ne'
  simp only [Function.comp_apply,V,scale,W4,F]
  field_simp
  ring

theorem root_slope_far (hf : Canonical f p q) (hb : 0 < f.Q.xy) :
    -(-f.Q.xy)*√(-f.Q.xx/(1-f.Q.yy))/(-f.Q.xx) = √(Balance.atInfinity f) := by
  have hA := neg_pos.mpr hf.leading
  have hB := sub_pos.mpr hf.power.2
  have h := div_pos hA hB
  rw [neg_neg,← sqrt_sq (div_pos (mul_pos hb (sqrt_pos.mpr h)) hA).le]
  congr 1
  rw [div_pow,mul_pow,sq_sqrt h.le,Balance.atInfinity]
  field_simp

theorem far_end (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hb : 0 < f.Q.xy) :
    Tendsto (U f a) atTop atTop ∧
    Tendsto (slopeAt f a) atTop (𝓝 (√(Balance.atInfinity f))) := by
  have hn := focus_ne hf ha
  have hw := scale_atTop hf hn
  have hr := sub_pos.mpr hf.power.2
  have hp := neg_pos.mpr hf.leading
  have hz (t : ℝ) : 0 < scale f a t :=
    mul_pos (sq_pos_of_ne_zero (X_ne hn t)) (H_pos f (X_ne hn t))
  have hg := quotient_top (fun t => (G_deriv f hn t).const_mul 2)
    (fun t => squared (Z := scale f a) (scale_deriv f hn t))
    (fun t => mul_pos (mul_pos (by norm_num) hr) (sq_pos_of_pos (hz t)))
    (by simpa only [sq] using hw.atTop_mul_atTop₀ hw) (normalized (r := 1-f.Q.yy) (far_W4 f hn))
  have he := ends hz hw (div_pos hp hr) hp.ne' hg (far_W2 f hn) (far_W4 f hn)
  rwa [root_slope_far hf hb] at he

end PositiveCycles.Profiles
