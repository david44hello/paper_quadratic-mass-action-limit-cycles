/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Spin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Straight sides of the two outer trapping regions -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Shape

def C : ℝ := 10^200*10^200
def R : ℝ := 10^200*10^200*10^200

variable (g : Shape) {x y : ℝ}

def line (x : ℝ) := -g.b/3+x/1000

theorem tilt (x : ℝ) : 0 < g.Q x (g.line x) - g.P x (g.line x)/1000 := by
  let A := 2/9-c/10^6-1/10^9
  let B := -(g.a-c*g.b/3+1/1000-g.b/1500)/1000
  let D := g.b*(1-g.b/3)/3000
  have he : g.Q x (g.line x) - g.P x (g.line x)/1000 = A*x^2+B*x+D := by
    unfold line P Q A B D
    ring
  have ha : 1/5 < A := by unfold A; linarith [c_bounds.2]
  have hb : -(1/500) < B ∧ B < 1/500 := by
    have hp := mul_pos c_bounds.1 (show 0 < g.b by linarith [g.hb])
    have hu := mul_le_mul_of_nonneg_left g.hb' c_bounds.1.le
    unfold B
    constructor <;> linarith [g.ha,g.hac,c_bounds.2,g.hb,g.hb']
  have hd : 1/10000 < D := by
    unfold D
    linarith only [mul_le_mul g.hb (show 1/3 ≤ 1-g.b/3 by linarith [g.hb'])
      (by norm_num : (0:ℝ) ≤ 1/3) (by linarith [g.hb] : 0 ≤ g.b)]
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_right ha.le (sq_nonneg x)
  rcases le_total 0 x with hx|hx
  · linarith only [hd,h₁,mul_le_mul_of_nonneg_right hb.1.le hx,sq_nonneg (x-1/200)]
  · linarith only [hd,h₁,mul_le_mul_of_nonpos_right hb.2.le hx,sq_nonneg (x+1/200)]

theorem floor (hx : g.line x ≤ -(7/10)) : 0 < g.Q x (-(7/10)) := by
  unfold line at hx
  exact mul_pos_of_neg_of_neg (by linarith [g.hb']) (by linarith [g.hb',g.hb])

theorem east (hy : -(7/10) ≤ y) (hu : y ≤ R) : g.P R y < 0 := by
  have hr : 10 < R := by norm_num [R]
  have h₀ : 0 < R := by linarith
  have ha := mul_le_mul_of_nonneg_right (g.hac.trans c_bounds.2.le) h₀.le
  have hc := mul_le_mul_of_nonneg_right c_bounds.2.le h₀.le
  have h₁ := mul_le_mul_of_nonneg_left hu (mul_nonneg c_bounds.1.le h₀.le)
  have h₂ := sq_le_sq₀ (abs_nonneg y) h₀.le |>.mpr (abs_le.mpr ⟨by linarith,hu⟩)
  rw [sq_abs] at h₂
  unfold P
  linarith only [ha,hu,h₀,h₁,h₂,mul_le_mul_of_nonneg_right hc h₀.le,
    mul_lt_mul_of_pos_right hr h₀]

theorem roof (hy : 10 ≤ y) (hl : -(y/10) ≤ x) (hu : x ≤ y) :
    0 < g.P x y - 2*g.Q x y := by
  have hp : 0 < y := by linarith
  have hpos := mul_pos hp hp
  unfold P Q
  rcases le_total 0 x with hx|hx
  · linarith only [hpos,hp,mul_nonneg g.ha.le hx,
      mul_nonneg (mul_nonneg c_bounds.1.le hx) hp.le,
      mul_le_mul_of_nonneg_left hu hx,mul_nonneg hx hp.le,mul_le_mul_of_nonneg_left g.hb hx,hx]
  · have hc := mul_le_mul_of_nonpos_right c_bounds.2.le (mul_nonpos_of_nonpos_of_nonneg hx hp.le)
    have ha := mul_le_mul_of_nonpos_right (g.hac.trans c_bounds.2.le) hx
    linarith only [hc,ha,hpos,hp,hl,mul_le_mul_of_nonpos_left g.hb' hx,
      mul_le_mul_of_nonneg_right hl hp.le,mul_le_mul_of_nonpos_right hl hx,
      mul_le_mul_of_nonneg_right hy hp.le]

end Shape

end Charts.Chen
end PositiveCycles
