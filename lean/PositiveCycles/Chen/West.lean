/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Walls
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The curved left edge at large radius -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Shape

variable (g : Shape) {a t x y : ℝ}

theorem west_size (ha : 0 < a) (ht : 3/10 ≤ t) (he : a^100 = C*t^99) :
    1000 < a := by
  by_contra! hn
  have hh := pow_le_pow_left₀ ha.le hn 100
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/10) ht 99)
    (show 0 ≤ C by norm_num [C])
  have hl : (1000:ℝ)^100 < C*(3/10)^99 := by norm_num [C]
  exact hl.not_ge (hu.trans (he.symm.trans_le hh))

theorem cubic (ha : 1000 < a) (ht : 0 < t) :
    0 < 22*a^3 - 3*a^2*t - 100*a*t^2 + 100*t^3 - 198*a^2 - 100*t^2 := by
  have hp : 0 < a := by linarith
  have h₁ := mul_nonneg (sq_nonneg (t-20/27*a)) (show 0 ≤ t+10/27*a by positivity)
  have h₂ := mul_nonneg (sq_nonneg (t-a)) (show 0 ≤ t+2*a by positivity)
  have h₃ := mul_lt_mul_of_pos_right ha (sq_pos_of_pos hp)
  rcases le_total t a with h|h
  · linarith only [h₁,h₂,h₃,sq_nonneg a,pow_pos hp 3,pow_pos ht 3,pow_le_pow_left₀ ht.le h 2]
  · linarith only [h₁,h₂,h₃,sq_nonneg a,pow_pos hp 3,pow_pos ht 3,
      mul_lt_mul_of_pos_right (ha.trans_le h) (sq_pos_of_pos ht)]

theorem west_sign (ha : 1000 < a) (ht : 0 < t) :
    0 < 99*a*g.Q (-a) (t-1) + 100*t*g.P (-a) (t-1) := by
  have hp : 0 < a := by linarith
  have h₁ := mul_le_mul_of_nonneg_right g.hb (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right c_bounds.2.le (show 0 ≤ a*t^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right g.hac (show 0 ≤ a*t by positivity)
  unfold P Q
  linarith only [h₁,h₂,h₃,cubic ha ht]

theorem west (hx : x < 0) (hy : -(7/10) ≤ y) (he : x^100 = C*(y+1)^99) :
    0 < C*(99*(y+1)^98*g.Q x y) - 100*x^99*g.P x y := by
  have hp : 0 < y+1 := by linarith
  have ha := west_size (neg_pos.mpr hx) (show 3/10 ≤ y+1 by linarith)
    (by rw [show (-x)^100 = x^100 by ring,he])
  have h := g.west_sign ha hp
  rw [neg_neg,add_sub_cancel_right] at h
  apply pos_of_mul_pos_right _ hp.le
  have hb := mul_pos (pow_pos (neg_pos.mpr hx) 99) h
  convert hb using 1
  linear_combination -99*g.Q x y*he

theorem width (hy : -(7/10) ≤ y) (hc : x^100 ≤ C*(y+1)^99)
    (hz : R+x = 2*y) : -(y/10) ≤ x := by
  have ht : 0 < y+1 := by linarith
  have hr : 10 < R := by norm_num [R]
  have h₁ : R/4 < y := by
    by_contra! hn
    have ha : C < -x := by linarith [show 2*C < R by norm_num [C,R]]
    have hb : y+1 ≤ -x := by linarith
    have hh := mul_lt_mul_of_pos_right ha (pow_pos ht 99)
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hb 99) (by linarith : 0 ≤ -x)
    have he : -x*(-x)^99 = x^100 := by ring
    exact hh.not_ge (hm.trans (he.trans_le hc))
  by_contra! hn
  have ha : y+1 ≤ 20*(-x) := by linarith
  have hm := pow_le_pow_left₀ ht.le ha 100
  have he : (20*(-x))^100 = 20^100*x^100 := by ring
  have hb : 20^100*C < y+1 := by linarith [show 4*20^100*C < R by norm_num [C,R]]
  have hh := mul_lt_mul_of_pos_right hb (pow_pos ht 99)
  rw [he] at hm
  have hd := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 20^100 by positivity)
  rw [show (y+1)^100 = (y+1)*(y+1)^99 by rw [← pow_succ']] at hm
  rw [mul_assoc] at hh
  exact hh.not_ge (hm.trans hd)

end Shape

end Charts.Chen
end PositiveCycles
