/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Additivity
public import PositiveCycles.Coverage.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coordinate triangle as a circuit -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Slices Circuit Triangle
open scoped unitInterval Classical

def boundaryPath (R : ℝ) : Circuit where
  b := ⟨bottom R, by unfold bottom; fun_prop⟩
  d := ⟨Triangle.diagonal R, by unfold Triangle.diagonal; fun_prop⟩
  l := ⟨left R, by unfold left; fun_prop⟩
  start := by change bottom R 0 = left R 0; simp [bottom, left]
  corner := by change bottom R 1 = Triangle.diagonal R 0; simp [bottom, Triangle.diagonal]
  finish := by change Triangle.diagonal R 1 = left R 1; ext <;> simp [Triangle.diagonal, left]

def triangleInterior (R : ℝ) (z : Point) := Positive z ∧ z.1 + z.2 < R

theorem value_plane (f : Field) (z : Point) : value f z = plane (f.eval z) :=
  Complex.ext (value_re _ _) (value_im _ _)

theorem boundary_change {R : ℝ} {f : Field} {n : ℤ} (hw : Winds f R n) :
    (boundaryPath R).Change (fun z => plane (f.eval z)) (n * (2*π)) := by
  obtain ⟨b,d,l,hb,hd,hl,he⟩ := hw
  refine ⟨b,d,l,fun t => (hb.2 t).trans (value_plane _ _),
    fun t => (hd.2 t).trans (value_plane _ _),fun t => (hl.2 t).trans (value_plane _ _), ?_⟩
  simp only [jump, Complex.add_im, Complex.sub_im, hb.1, hd.1, hl.1]
  linarith

/-- An argument increment strictly between minus pi and pi is positive
exactly when the oriented determinant of the endpoints is positive. -/
theorem angle_sign {a : ℂ} {p q : Point} (hp : plane p ≠ 0)
    (he : Complex.exp a = plane q / plane p) (ha : |a.im| < π) :
    0 < a.im ↔ 0 < cross p q := by
  have h₀ : 0 < Complex.normSq (plane p) :=
    (Complex.normSq_nonneg _).lt_of_ne (Ne.symm (mt Complex.normSq_eq_zero.mp hp))
  have h₁ : (Complex.exp a).im = cross p q / Complex.normSq (plane p) := by
    rw [he, Complex.div_im, ← sub_div]
    simp only [plane,cross]
    ring
  have hh : 0 < sin a.im ↔ 0 < cross p q := by
    have hpos := div_pos_iff_of_pos_right (a := cross p q) h₀
    rw [← h₁, Complex.exp_im, mul_pos_iff_of_pos_left (exp_pos _)] at hpos
    exact hpos
  rw [← hh]
  exact ⟨fun h => sin_pos_of_pos_of_lt_pi h (abs_lt.mp ha).2, fun h =>
    lt_of_not_ge (fun hl => h.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le hl (abs_lt.mp ha).1.le))⟩

theorem edge_sign {g : C(I,ℂ)} {p q : Point} (hp : Complex.exp (g 0) = plane p)
    (hq : Complex.exp (g 1) = plane q) (ha : |(jump g).im| < π) :
    0 < (jump g).im ↔ 0 < cross p q :=
  angle_sign (hp.symm.trans_ne (Complex.exp_ne_zero _))
    (by rw [jump, Complex.exp_sub, hp, hq]) ha

theorem back_sign {g : C(I,ℂ)} {p q : Point} (hp : Complex.exp (g 0) = plane p)
    (hq : Complex.exp (g 1) = plane q) (ha : |(jump g).im| < π) :
    0 < -(jump g).im ↔ 0 < cross q p := by
  rw [← Complex.neg_im]
  apply angle_sign (hq.symm.trans_ne (Complex.exp_ne_zero _))
  · rw [jump, neg_sub, Complex.exp_sub, hp, hq]
  · rwa [Complex.neg_im, abs_neg]

end Coverage
end PositiveCycles
