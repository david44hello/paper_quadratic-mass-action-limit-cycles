/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Levels
public import PositiveCycles.Cherkas.Damping
public import PositiveCycles.Cherkas.Nested
import Mathlib.Tactic.Ring

/-! # Orienting the chosen half-line toward the damping zero -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Cherkas Balance Levels

/-- The projective direction δ orders the horizontal coordinate. -/
def δ (f : Field) (a : ℝ) := a * span f

def bottom (f : Field) := min (atZero f) (atInfinity f)
def top (f : Field) := max (atZero f) (atInfinity f)

structure Aim (f : Field) (a : ℝ) : Prop where
  chosen : Selected f a
  nz : a ≠ 0
  restoring : ∀ x, 0 < a*x → x ≠ a → 0 < (x-a)*force f x
  root : W4 f a = 0
  noRoot : ∀ x, 0 < a*x → x ≠ a → W4 f x ≠ 0
  slope : ∀ x, 0 < a*x → HasDerivAt (primitive f) (damp f x) x
  sign : ∃ b, 0 < a*b ∧ b ≠ a ∧ damp f b = 0 ∧
    ∀ x, 0 < a*x → x ≠ b → (x-b)*damp f x < 0

variable {f : Field} {a x y : ℝ}

theorem aim {p q : Point} (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (hs : Selected f a) : Aim f a :=
  ⟨hs,focus_ne hf.1 ha,(Cherkas.restoring hf.1 ha).2,
    (W4_zero hf.1 (focus_ne hf.1 ha)).mpr ha,
    fun _ hx hn he => hn (only_root hf.1 ha hx he),
    fun _ hx => primitive_deriv hf.1 (right_ne_zero_of_mul hx.ne'),damping hf ha⟩

namespace Aim

variable (d : Aim f a)
include d

theorem dir : δ f a ≠ 0 := mul_ne_zero d.nz d.chosen.distinct

theorem bot_pos : 0 < bottom f := lt_min d.chosen.zero_pos d.chosen.infinity_pos

theorem lower (hx : 0 < a*x) (hl : δ f a*(x-a) < 0) : bottom f < Z f x := by
  have hs : 0 < a^2 * (-(span f * ((x-a)*x))) := by
    convert mul_pos hx (neg_pos.mpr hl) using 1
    unfold δ
    ring
  have hn := neg_pos.mp (pos_of_mul_pos_right hs (sq_nonneg _))
  rcases d.chosen.distinct.lt_or_gt with h|h
  · have h₀ := pos_of_mul_neg_right hn h.le
    have h₁ := d.chosen.outer hx h₀
    exact (min_le_right _ _).trans_lt (sub_pos.mp (pos_of_mul_neg_right h₁ h.le))
  · have h₀ := neg_of_mul_neg_right hn h.le
    have h₁ := d.chosen.inner hx h₀
    exact (min_le_left _ _).trans_lt (sub_pos.mp (pos_of_mul_pos_right h₁ h.le))

theorem upper (hx : 0 < a*x) (hr : 0 < δ f a*(x-a)) : Z f x < top f := by
  have hs : 0 < a^2 * (span f * ((x-a)*x)) := by
    convert mul_pos hx hr using 1
    unfold δ
    ring
  have hn := pos_of_mul_pos_right hs (sq_nonneg _)
  rcases d.chosen.distinct.lt_or_gt with h|h
  · have h₀ := neg_of_mul_pos_right hn h.le
    have h₁ := d.chosen.inner hx h₀
    exact (sub_neg.mp (neg_of_mul_pos_right h₁ h.le)).trans_le (le_max_left _ _)
  · have h₀ := pos_of_mul_pos_right hn h.le
    have h₁ := d.chosen.outer hx h₀
    exact (sub_neg.mp (neg_of_mul_neg_right h₁ h.le)).trans_le (le_max_right _ _)

theorem ordered (hx : 0 < a*x) (hy : 0 < a*y)
    (hs : 0 < (x-a)*(y-a)) (hd : 0 < δ f a*(y-x))
    (hm : Middle f (Z f x) ∨ Middle f (Z f y)) : Z f x < Z f y := by
  rcases d.dir.lt_or_gt with hh|hh
  · have hlt := sub_neg.mp (neg_of_mul_pos_right hd hh.le)
    exact sub_neg.mp (neg_of_mul_pos_right (d.chosen.order hy hx hlt
      ((mul_comm _ _).trans_gt hs) hm.symm) hh.le)
  · have hlt := sub_pos.mp (pos_of_mul_pos_right hd hh.le)
    exact sub_pos.mp (pos_of_mul_pos_right (d.chosen.order hx hy hlt hs hm) hh.le)

end Aim

end Comparison
end PositiveCycles
