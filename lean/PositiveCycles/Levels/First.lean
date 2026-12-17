/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Levels.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Strict negativity propagates toward the origin at the first level -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Levels

open Cherkas Balance

variable {f : Field} {p q : Point} {a c x y : ℝ}

theorem zero_form (hf : Regular f p q) (hs : OccupiedSides f) :
    ∃ A B D : ℝ, 0 < A ∧ D < 0 ∧ ∀ x, P f (atZero f) x = x^2*(A*x^2+B*x+D) := by
  obtain ⟨b,d,h⟩ := expansion hf (atZero f)
  let A := (-f.Q.xx)*(span f)^2
  let B := span f*b
  let D := span f*d
  have hn := span_ne hf hs
  have hA : 0 < A := mul_pos (neg_pos.mpr hf.1.leading) (sq_pos_of_ne_zero hn)
  have he (x) : P f (atZero f) x = x^2*(A*x^2+B*x+D) := by
    rw [P,h]
    unfold A B D quartic span
    ring
  refine ⟨A,B,D,hA,?_,he⟩
  obtain ⟨⟨x,hx,h₁⟩,y,hy,h₂⟩ := negative hs hn (atZero f)
  rw [he] at h₁ h₂
  rcases le_total B 0 with hb|hb
  · linarith only [neg_of_mul_neg_right h₁ (sq_nonneg x),
      mul_nonneg hA.le (sq_nonneg x),mul_nonneg_of_nonpos_of_nonpos hb hx.le]
  · linarith only [neg_of_mul_neg_right h₂ (sq_nonneg y),
      mul_nonneg hA.le (sq_nonneg y),mul_nonneg hb hy.le]

theorem inward (hf : Regular f p q) (hs : OccupiedSides f) (a : ℝ) : Inward f a := by
  obtain ⟨A,B,D,hA,hD,he⟩ := zero_form hf hs
  intro x y hx hy hxy hn
  have h₁ : 0 < x*y := by
    have hp := mul_pos hx hy
    apply pos_of_mul_pos_right _ (sq_nonneg a)
    convert hp using 1
    ring
  have h₂ : 0 < y^2-x*y := by linarith only [radial hy hxy]
  rw [he] at hn ⊢
  apply mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (right_ne_zero_of_mul hx.ne'))
  apply neg_of_mul_neg_right _ (sq_nonneg y)
  have h₃ := mul_neg_of_pos_of_neg h₁ (neg_of_mul_neg_right hn (sq_nonneg y))
  have h₄ := mul_neg_of_pos_of_neg h₂ (sub_neg.mpr (hD.trans (mul_pos hA h₁)))
  linarith only [h₃,h₄]

end Levels
end PositiveCycles
