/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.TrianglePath
import Mathlib.Tactic.Ring

/-! # Three determinants detect the strict interior of the triangle

An edge viewed from a point off the boundary has angular change strictly
between minus pi and pi. The three oriented determinants are proportional
to the three defining linear inequalities of the triangle.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Slices Circuit Triangle
open scoped unitInterval Classical

variable {p : Point} {R : ℝ} {g : C(I, ℂ)}

theorem bottom_sign (hr : 0 < R) (h : ∀ t, Complex.exp (g t) = radius p (bottom R t)) :
    |(jump g).im| < π ∧ (0 < (jump g).im ↔ 0 < p.2) := by
  have ha : |(jump g).im| < π := by
    rw [jump, Complex.sub_im]
    refine segment_change (u := plane (0-p)) (v := plane (R,0)) ?_
    intro t
    rw [h]
    apply Complex.ext <;> simp [radius, plane, bottom]
    ring
  have he : cross (bottom R 0 - p) (bottom R 1 - p) = R*p.2 := by
    simp [bottom,cross]
    ring
  exact ⟨ha, (edge_sign (h 0) (h 1) ha).trans (by rw [he, mul_pos_iff_of_pos_left hr])⟩

theorem diagonal_sign (hr : 0 < R)
    (h : ∀ t, Complex.exp (g t) = radius p (Triangle.diagonal R t)) :
    |(jump g).im| < π ∧ (0 < (jump g).im ↔ p.1+p.2 < R) := by
  have ha : |(jump g).im| < π := by
    rw [jump, Complex.sub_im]
    refine segment_change (u := plane ((R,0)-p)) (v := plane (-R,R)) ?_
    intro t
    rw [h]
    apply Complex.ext <;> simp [radius, plane, Triangle.diagonal] <;> ring
  have he : cross (Triangle.diagonal R 0 - p) (Triangle.diagonal R 1 - p) =
      R*(R-(p.1+p.2)) := by
    simp [Triangle.diagonal,cross]
    ring
  refine ⟨ha, (edge_sign (h 0) (h 1) ha).trans ?_⟩
  rw [he, mul_pos_iff_of_pos_left hr, sub_pos]

theorem left_sign (hr : 0 < R) (h : ∀ t, Complex.exp (g t) = radius p (left R t)) :
    |-(jump g).im| < π ∧ (0 < -(jump g).im ↔ 0 < p.1) := by
  have ha : |(jump g).im| < π := by
    rw [jump, Complex.sub_im]
    refine segment_change (u := plane (0-p)) (v := plane (0,R)) ?_
    intro t
    rw [h]
    apply Complex.ext <;> simp [radius, plane, left]
    ring
  have he : cross (left R 1 - p) (left R 0 - p) = R*p.1 := by
    simp [left,cross]
    ring
  exact ⟨by rwa [abs_neg], (back_sign (h 0) (h 1) ha).trans
    (by rw [he, mul_pos_iff_of_pos_left hr])⟩

end Coverage
end PositiveCycles
