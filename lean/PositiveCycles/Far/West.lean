/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.Walls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # A curved left edge for the trapping region -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

variable {a x y : ℝ}

theorem left_estimate (ha : 0 < a) (hy : 0 < y) :
    3*a^3 + 34*a^2*y - 3*a^2 - 20*a*y^2 + 4*y^3 - 4*y^2 <
      3*a*Q (-a) y + 4*y*P (-a) y := by
  obtain ⟨_,hl,_,hc,hm,_⟩ := bounds
  have h₁ := mul_lt_mul_of_pos_right (show 74 < 3*song.M by linarith) (mul_pos (sq_pos_of_pos ha) hy)
  have h₂ := mul_lt_mul_of_pos_right hc (mul_pos ha (sq_pos_of_pos hy))
  have h₃ := mul_neg_of_neg_of_pos hl (mul_pos ha hy)
  unfold Q P
  linarith only [h₁,h₂,h₃]

theorem left_small (ha : 0 < a) (hy : 1/30 ≤ y) (hu : y ≤ 16) (he : a^4 = C*y^3) :
    0 < 3*a*Q (-a) y + 4*y*P (-a) y := by
  have hp : 0 < y := by linarith
  have h₁ : 1 < a := by
    by_contra! hn
    have hl := pow_le_pow_left₀ ha.le hn 4
    have h := pow_le_pow_left₀ (by norm_num) hy 3
    unfold C at he
    linarith
  have h₂ : 20*y < a := by
    by_contra! hn
    have hl := pow_le_pow_left₀ ha.le hn 4
    have h := mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le 3)
    unfold C at he
    linarith only [hl,h,he,pow_pos hp 3]
  have h₃ : 4*y < a^2 := by nlinarith
  apply lt_trans _ (left_estimate ha hp)
  linarith only [mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos ha),
    mul_lt_mul_of_pos_right h₂ (mul_pos ha hp),mul_lt_mul_of_pos_right h₃ hp,
    pow_pos hp 3,mul_pos (sq_pos_of_pos ha) hp]

theorem left_large (ha : 0 < a) (hy : 16 ≤ y) :
    0 < 3*a*Q (-a) y + 4*y*P (-a) y := by
  have hp : 0 < y := by linarith
  apply lt_trans _ (left_estimate ha hp)
  linarith only [mul_nonneg (sq_nonneg (3*a-y)) hp.le,
    mul_le_mul_of_nonneg_right hy (sq_nonneg a),mul_le_mul_of_nonneg_right hy (sq_nonneg y),
    pow_pos ha 3,sq_nonneg y,sq_nonneg a]

theorem west (hx : x < 0) (hy : 1/30 ≤ y) (he : x^4 = C*y^3) :
    0 < C * (3*y^2*Q x y) - 4*x^3*P x y := by
  have ha := neg_pos.mpr hx
  have hp : 0 < y := by linarith
  have h : 0 < 3*(-x)*Q x y + 4*y*P x y := by
    rcases le_total y 16 with hu|hu
    · simpa only [neg_neg] using left_small ha hy hu (by rw [show (-x)^4 = x^4 by ring,he])
    · simpa only [neg_neg] using left_large ha hu
  apply pos_of_mul_pos_right _ hp.le
  have hn := mul_pos (pow_pos ha 3) h
  convert hn using 1
  linear_combination -3 * Q x y * he

theorem width (hy : 1/30 ≤ y) (hc : x^4 ≤ C*y^3)
    (hz : R = 2*y-x) : -(y/100) ≤ x := by
  have hp : 0 < y := by linarith
  have hr : 0 < R := by norm_num [R]
  have h₁ : R/3 ≤ y := by
    by_contra! hn
    have ha := pow_le_pow_left₀ (show 0 ≤ R/3 by positivity)
      (show R/3 ≤ -x by linarith) 4
    have hb := pow_le_pow_left₀ hp.le hn.le 3
    unfold R C at *
    linarith only [ha,hb,hc]
  by_contra! hn
  have ha := pow_le_pow_left₀ (show 0 ≤ y/100 by positivity)
    (show y/100 ≤ -x by linarith) 4
  have hb := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp.le 3)
  unfold R C at *
  linarith only [ha,hb,hc,pow_pos hp 3]

end Charts.Far
end PositiveCycles
