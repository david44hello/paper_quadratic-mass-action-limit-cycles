/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Levels.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two roots on each ray at a strict intermediate level -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Levels

open Cherkas Balance

variable {f : Field} {p q : Point} {a c x y : ℝ}

structure Window (f : Field) (a c : ℝ) where
  l : ℝ
  r : ℝ
  split : l < r
  fact : ∀ x, 0 < a*x → ∃ k > 0, P f c x = k*(x-l)*(x-r)

theorem leading_pos (hf : Regular f p q) (hc : Middle f c) :
    0 < span f * ((-f.Q.xx)*(atInfinity f-c)) := by
  have hn := neg_pos.mpr hf.1.leading
  unfold Middle Set.uIoo at hc
  unfold span
  rcases le_total (atZero f) (atInfinity f) with h|h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h] at hc
    exact mul_pos (sub_pos.mpr (hc.1.trans hc.2)) (mul_pos hn (sub_pos.mpr hc.2))
  · rw [inf_eq_right.mpr h,sup_eq_left.mpr h] at hc
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (hc.1.trans hc.2)) (mul_neg_of_pos_of_neg hn (sub_neg.mpr hc.1))

theorem window (hf : Regular f p q) (hs : OccupiedSides f) (ha : a ≠ 0)
    (hc : Middle f c) : Nonempty (Window f a c) := by
  obtain ⟨i,j,k,l,h₁,h₂,h₃,h₄,he⟩ := middle_roots hf hs hc
  let A := span f * ((-f.Q.xx)*(atInfinity f-c))
  have hp : 0 < A := leading_pos hf hc
  rcases ha.lt_or_gt with h|h
  · refine ⟨⟨i,j,h₁,?_⟩⟩
    intro x hx
    have hh := neg_of_mul_pos_right hx h.le
    refine ⟨A*((x-k)*(x-l)),mul_pos hp (mul_pos_of_neg_of_neg
      (sub_neg.mpr (hh.trans h₃)) (sub_neg.mpr (hh.trans (h₃.trans h₄)))),?_⟩
    rw [P,he]
    unfold A
    ring
  · refine ⟨⟨k,l,h₄,?_⟩⟩
    intro x hx
    have hh := pos_of_mul_pos_right hx h.le
    refine ⟨A*((x-i)*(x-j)),mul_pos hp (mul_pos
      (sub_pos.mpr ((h₁.trans h₂).trans hh)) (sub_pos.mpr (h₂.trans hh))),?_⟩
    rw [P,he]
    unfold A
    ring

namespace Window

variable (w : Window f a c)

theorem negative_iff (hx : 0 < a*x) : P f c x < 0 ↔ x ∈ Ioo w.l w.r := by
  obtain ⟨k,hk,he⟩ := w.fact x hx
  have hneg (z : ℝ) : k*z < 0 ↔ z < 0 :=
    ⟨fun h => neg_of_mul_neg_right h hk.le, mul_neg_of_pos_of_neg hk⟩
  rw [he,mul_assoc,hneg,mul_neg_iff]
  constructor
  · rintro (⟨hl,hr⟩|⟨hl,hr⟩)
    · exact ⟨sub_pos.mp hl,sub_neg.mp hr⟩
    · linarith [w.split]
  · exact fun h => Or.inl ⟨sub_pos.mpr h.1,sub_neg.mpr h.2⟩

theorem root (hx : 0 < a*x) (he : P f c x = 0) : x = w.l ∨ x = w.r := by
  obtain ⟨k,hk,hx'⟩ := w.fact x hx
  simpa only [hx',mul_eq_zero,hk.ne',false_or,sub_eq_zero] using he

theorem before (hx : 0 < a*x) (hl : x < w.l) : 0 < P f c x := by
  obtain ⟨k,hk,he⟩ := w.fact x hx
  rw [he,mul_assoc]
  exact mul_pos hk (mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr (hl.trans w.split)))

theorem after (hx : 0 < a*x) (hr : w.r < x) : 0 < P f c x := by
  obtain ⟨k,hk,he⟩ := w.fact x hx
  rw [he]
  exact mul_pos (mul_pos hk (sub_pos.mpr (w.split.trans hr))) (sub_pos.mpr hr)

end Window

end Levels
end PositiveCycles
