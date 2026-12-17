/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Levels.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Order at any point with a strict intermediate value -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Levels

open Cherkas Balance

variable {f : Field} {p q : Point} {a c x y : ℝ}

theorem Window.oriented (w : Window f a c) (ha : a ≠ 0) (hp : P f c a < 0)
    (hx : 0 < a*x) (hy : 0 < a*y) (hn : x ≠ y)
    (hh : 0 < (x-a)*(y-a)) (he : P f c x = 0) : 0 < (y-x)*(y-a)*P f c y := by
  have hv := (w.negative_iff (mul_self_pos.mpr ha)).mp hp
  obtain ⟨k,hk,hk'⟩ := w.fact y hy
  have hs := mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.symm))
  rcases w.root hx he with h|h
  · have hl := h.trans_lt hv.1
    have hu : y < a := sub_neg.mp (neg_of_mul_pos_right hh (sub_neg.mpr hl).le)
    have hv' := mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr (hu.trans hv.2))
    convert mul_pos hs hv' using 1
    rw [hk',h]
    ring
  · have hr := hv.2.trans_eq h.symm
    have hu : a < y := sub_pos.mp (pos_of_mul_pos_right hh (sub_pos.mpr hr).le)
    have hv' := mul_pos (sub_pos.mpr hu) (sub_pos.mpr (hv.1.trans hu))
    convert mul_pos hs hv' using 1
    rw [hk',h]
    ring

namespace Choice
variable (d : Choice f p q a)
include d

theorem sign_W4 (hx : 0 < a*x) (hn : x ≠ a) : 0 < a*(x-a)*W4 f x := by
  have hp := (restoring d.regular.1 d.atFocus).2 x hx hn
  have hn' := right_ne_zero_of_mul hx.ne'
  apply pos_of_mul_pos_left _ (sq_nonneg (H f x))
  convert mul_pos hx hp using 1
  unfold force
  field_simp

theorem ordered_at (hx : 0 < a*x) (hy : 0 < a*y) (hn : x ≠ y)
    (hh : 0 < (x-a)*(y-a)) (hm : Middle f (Z f x)) :
    0 < (y-x)*(a*span f*(Z f y-Z f x)) := by
  obtain ⟨w⟩ := window d.regular d.sides d.nonzero hm
  have hw₁ := d.sign_W4 hx (sub_ne_zero.mp (left_ne_zero_of_mul hh.ne'))
  have hw₂ := d.sign_W4 hy (sub_ne_zero.mp (right_ne_zero_of_mul hh.ne'))
  have he : P f (Z f x) x = 0 := by rw [P_eq f _ (right_ne_zero_of_mul hw₁.ne'),sub_self,mul_zero,zero_mul]
  have hp := w.oriented d.nonzero (d.focus _) hx hy hn hh he
  rw [P_eq f _ (right_ne_zero_of_mul hw₂.ne')] at hp
  apply pos_of_mul_pos_left _ hw₂.le
  convert mul_pos (sq_pos_of_ne_zero d.nonzero) hp using 1
  ring

theorem order (hx : 0 < a*x) (hy : 0 < a*y) (hlt : x < y) (hh : 0 < (x-a)*(y-a))
    (hm : Middle f (Z f x) ∨ Middle f (Z f y)) : 0 < a*span f*(Z f y-Z f x) := by
  rcases hm with h|h
  · exact pos_of_mul_pos_right (d.ordered_at hx hy hlt.ne hh h) (sub_pos.mpr hlt).le
  · rw [mul_comm] at hh
    have hn := neg_of_mul_pos_right (d.ordered_at hy hx hlt.ne' hh h) (sub_neg.mpr hlt).le
    linarith only [hn]

end Choice

end Levels
end PositiveCycles
