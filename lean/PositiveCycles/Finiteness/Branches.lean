/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.InverseRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Matching both radial branches including the direction reversal at negative abscissa -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

namespace Coord
variable (c : Coord f a)

theorem upper_slope (hf : Canonical f p q)
    (ha : a = p.1 ∨ a = q.1) (hb : 0 < f.Q.xy) :
    Slope c.profile (√(Balance.atInfinity f)) := by
  refine ⟨c.start,fun t _ => (c.hd t).differentiableAt,c.smooth.continuousOn,?_⟩
  have hl := (far_end hf ha hb).2.comp c.e.symm.tendsto_atTop
  refine hl.congr' ?_
  filter_upwards [c.e.symm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with t ht
  rw [Function.comp_apply,(c.hd t).deriv,speed,ite_eq_right ht.ne',
    signed,ite_eq_right ht.not_gt,slopeAt,div_div_eq_mul_div]

theorem lower_slope (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1) :
    Slope c.back (√(Balance.atZero f)) := by
  refine ⟨by simp [back,c.start],fun t _ => (c.back_hd t).differentiableAt,
    c.smooth_back.continuousOn,?_⟩
  have ht := c.e.symm.tendsto_atBot.comp tendsto_neg_atTop_atBot
  refine ((zero_end hf ha).2.comp ht).congr' ?_
  filter_upwards [ht.eventually (eventually_lt_atBot 0)] with t h
  change c.e.symm (-t) < 0 at h
  change slopeAt f a (c.e.symm (-t)) = _
  rw [(c.back_hd t).deriv,(c.hd _).deriv,speed,ite_eq_right h.ne,
    signed,ite_eq_left h,slopeAt,div_div_eq_mul_div]
  ring

theorem at_abscissa {w : ℝ} (hw : 0 < a*w) :
    ∃ t, X a t = w := by
  have hd := div_pos_iff.mpr (mul_pos_iff.mp ((mul_comm a w).symm.trans_gt hw))
  exact ⟨log (w/a),by rw [X,exp_log hd,mul_div_cancel₀ _ (left_ne_zero_of_mul hw.ne')]⟩

theorem right_branch {w : ℝ} (hw : 0 < a*w) (hh : 0 < (w-a)*a) :
    c.profile (radius f a w) = primitive f a - primitive f w := by
  obtain ⟨t,rfl⟩ := at_abscissa hw
  have ht : 0 < t := by
    have he : (X a t-a)*a = (exp t-1)*a^2 := by unfold X; ring
    rw [he] at hh
    exact one_lt_exp_iff.mp (sub_pos.mp (pos_of_mul_pos_left hh (sq_nonneg _)))
  change c.profile (U f a t) = _
  rw [← show signed f a t = U f a t from ite_eq_right ht.not_gt,profile,c.unsign]

theorem left_branch {w : ℝ} (hw : 0 < a*w) (hh : (w-a)*a < 0) :
    c.back (radius f a w) = primitive f a - primitive f w := by
  obtain ⟨t,rfl⟩ := at_abscissa hw
  have ht : t < 0 := by
    have he : (X a t-a)*a = (exp t-1)*a^2 := by unfold X; ring
    rw [he] at hh
    exact exp_lt_one_iff.mp (sub_neg.mp (neg_of_mul_neg_left hh (sq_nonneg _)))
  change c.profile (-U f a t) = _
  rw [← show signed f a t = -U f a t from ite_eq_left ht,profile,c.unsign]

end Coord

end PositiveCycles.Profiles
