/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Levels.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two one-sided bounds for matched values -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Levels

open Cherkas Balance

variable {f : Field} {p q : Point} {a c x y : ℝ}

structure Choice (f : Field) (p q : Point) (a : ℝ) : Prop where
  regular : Regular f p q
  sides : OccupiedSides f
  atFocus : a = p.1 ∨ a = q.1
  out : Outward f a

namespace Choice
variable (d : Choice f p q a)
include d

theorem focus (c : ℝ) : P f c a < 0 := focus_neg d.regular d.sides d.atFocus d.out c

theorem nonzero : a ≠ 0 := focus_ne d.regular.1 d.atFocus

theorem inner (hx : 0 < a*x) (hl : (x-a)*x < 0) :
    0 < span f * (Z f x - atZero f) := by
  have hw := inner_sign d.regular.1 d.atFocus hx hl
  have ht : a*x < a*a := radial (show 0 < x*a by rwa [mul_comm])
    (show x*x < x*a by linarith)
  have hh := inward d.regular d.sides a hx (mul_self_pos.mpr d.nonzero) ht (d.focus _)
  rw [P_eq f _ hw.ne] at hh
  exact pos_of_mul_neg_left hh hw.le

theorem outer (hx : 0 < a*x) (hl : 0 < (x-a)*x) :
    span f * (Z f x - atInfinity f) < 0 := by
  have hw := outer_sign d.regular.1 d.atFocus hx hl
  have ht : a*a < a*x := radial (show 0 < x*a by rwa [mul_comm])
    (show x*a < x*x by linarith)
  have hh := d.out (mul_self_pos.mpr d.nonzero) hx ht (d.focus _)
  rw [P_eq f _ hw.ne'] at hh
  exact neg_of_mul_neg_left hh hw.le

theorem match_level (hx : 0 < a*x) (hy : 0 < a*y) (hl : x < a) (hr : a < y)
    (he : Z f x = Z f y) : Middle f (Z f x) := by
  have hh : 0 < span f*(Z f x-atZero f) ∧ span f*(Z f x-atInfinity f) < 0 := by
    rcases d.nonzero.lt_or_gt with h|h
    · have h₁ := d.inner hy (mul_neg_of_pos_of_neg (sub_pos.mpr hr) (neg_of_mul_pos_right hy h.le))
      rw [← he] at h₁
      exact ⟨h₁,d.outer hx (mul_pos_of_neg_of_neg (sub_neg.mpr hl) (hl.trans h))⟩
    · have h₂ := d.outer hy (mul_pos (sub_pos.mpr hr) (h.trans hr))
      rw [← he] at h₂
      exact ⟨d.inner hx (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (pos_of_mul_pos_right hx h.le)),h₂⟩
  rcases (span_ne d.regular d.sides).lt_or_gt with hs|hs
  · exact mem_uIoo_of_gt (sub_pos.mp (pos_of_mul_neg_right hh.2 hs.le))
      (sub_neg.mp (neg_of_mul_pos_right hh.1 hs.le))
  · exact mem_uIoo_of_lt (sub_pos.mp (pos_of_mul_pos_right hh.1 hs.le))
      (sub_neg.mp (neg_of_mul_neg_right hh.2 hs.le))

end Choice

end Levels
end PositiveCycles
