/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A sign test on the second isocline at infinity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

/-- The same two straight factors, restricted to their top degrees. -/
theorem leading_factor (f : Field) (h c : ℝ) (z : Point) :
    f.P.top (1,h) * f.Q.top z - f.Q.top (1,h) * f.P.top z =
    (z.2 - h*z.1) * (second f h c).linear z := by
  simp only [Quad.top, second, Line.linear]
  ring

def Line.dir (l : Line) : Point := (-l.b, l.a)

@[simp] theorem Line.linear_dir (l : Line) : l.linear l.dir = 0 := by
  rw [Line.linear, Line.dir]
  simp only
  ring

def transverseTop (f : Field) (h : ℝ) (z : Point) := f.Q.top z - h * f.P.top z

/-- An identity for binary quadratics on four rays of the first quadrant. -/
theorem four_rays (f : Field) (h u v : ℝ) :
    h * transverseTop f h (v,u) =
      v*u*transverseTop f h (1,h) +
        (u-h*v) * (h*u*transverseTop f h (0,1) - v*transverseTop f h (1,0)) := by
  simp only [transverseTop, Quad.top]
  ring

/-- If the line misses the vertical ray and the leading vector has
opposite signs, the restriction of P to the line opens upwards. -/
theorem leading_positive {f : Field} {h c : ℝ} {l : Line} (hl : l = second f h c)
    (ha : 0 < f.P.top (1,h)) (hb : f.Q.top (1,h) < 0)
    (hp : 0 < f.P.yy) (hq : 0 < f.Q.xx) (hh : 0 ≤ h)
    (hu : 0 < l.a) (hv : l.b ≤ 0) (hs : 0 < l.a + h*l.b) :
    0 < f.P.top l.dir := by
  let A := f.P.top (1,h)
  let B := f.Q.top (1,h)
  let S := transverseTop f h
  have hB : B - h*A < 0 := sub_neg.mpr (hb.trans_le (mul_nonneg hh ha.le))
  have fact (z : Point) : A * f.Q.top z - B * f.P.top z = (z.2 - h*z.1) * l.linear z :=
    hl.symm ▸ leading_factor f h c z
  have hV : S (0,1) < 0 := by
    have he : A * S (0,1) = l.b + (B-h*A)*f.P.yy := by
      have he := fact (0,1)
      simp only [Line.linear, mul_zero, zero_add, sub_zero, mul_one, one_mul] at he
      have hp' : f.P.top (0,1) = f.P.yy := by simp [Quad.top]
      unfold S transverseTop
      rw [hp'] at he ⊢
      linarith only [he]
    exact neg_of_mul_neg_right (he.trans_lt (add_neg_of_nonpos_of_neg hv
      (mul_neg_of_neg_of_pos hB hp))) ha.le
  have hH : 0 < S (1,0) := by
    have he : B * S (1,0) = (B-h*A)*f.Q.xx - h^2*l.a := by
      have he := fact (1,0)
      simp only [Line.linear, mul_zero, add_zero, zero_sub, mul_one] at he
      have hq' : f.Q.top (1,0) = f.Q.xx := by simp [Quad.top]
      unfold S transverseTop
      rw [hq'] at he ⊢
      linear_combination h * he
    have hneg : B * S (1,0) < 0 := he.trans_lt
      (sub_neg.mpr ((mul_neg_of_neg_of_pos hB hq).trans_le (mul_nonneg (sq_nonneg h) hu.le)))
    exact pos_of_mul_neg_right hneg hb.le
  have hstrict : 0 < h := by
    rcases hh.eq_or_lt with h0 | h0
    · subst h
      simp [Quad.top] at hb
      linarith
    · exact h0
  have hdir : S l.dir < 0 := by
    have h₀ : S (1,h) < 0 := hB
    have ht : 0 < l.a - h * -l.b := by linarith
    have h₁ := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (neg_nonneg.mpr hv) hu.le) h₀.le
    have h₂ := mul_neg_of_pos_of_neg ht (sub_neg.mpr
      ((mul_neg_of_pos_of_neg (mul_pos hstrict hu) hV).trans_le
        (mul_nonneg (neg_nonneg.mpr hv) hH.le)))
    apply neg_of_mul_neg_right _ hstrict.le
    exact (four_rays f h l.a (-l.b)).trans_lt (add_neg_of_nonpos_of_neg h₁ h₂)
  have he : (B - h*A) * f.P.top l.dir = A * S l.dir := by
    have hh' := fact l.dir
    rw [Line.linear_dir, mul_zero] at hh'
    unfold S transverseTop
    linarith only [hh']
  exact pos_of_mul_neg_right (he.trans_lt (mul_neg_of_pos_of_neg ha hdir)) hB.le

end PositiveCycles
