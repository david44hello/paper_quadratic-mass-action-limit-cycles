/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Sparse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The normal component of the variational equation in the plane -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Isolation

def inner₂ (x y : Point) := x.1*y.1+x.2*y.2
def square (x : Point) := inner₂ x x
def jac (F : Field) (z w : Point) : Point := (F.P.slope z w,F.Q.slope z w)

def growth (F : Field) (a : ℝ) (x : Point) :=
  inner₂ (F.eval x) (jac F x (F.eval x)) + square (F.eval x) * (a-F.trace x)

/-- At a stationary pair of distinct points this expression must vanish. -/
def gap (F : Field) (a : ℝ) (x y : Point) :=
  square (F.eval y) * growth F a x +
    square (F.eval x) * (square (F.eval y) * F.trace (half y x) -
      inner₂ (F.eval y) (jac F (half y x) (F.eval y)))

variable {x y : Point} {F : Field} {a : ℝ}

theorem square_pos (h : x ≠ 0) : 0 < square x := by
  rw [square,inner₂]
  by_cases hx : x.1 = 0
  · have hy : x.2 ≠ 0 := fun he => h (Prod.ext hx he)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hy)
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg _)

theorem gap_diag (F : Field) (ha : a ≠ 0) (h : F.eval x ≠ 0) : gap F a x x ≠ 0 := by
  have he : half x x = x := by apply Prod.ext <;> simp only [half] <;> ring
  have hh : gap F a x x = square (F.eval x)^2*a := by
    rw [gap,he,growth]
    ring
  rw [hh]
  exact mul_ne_zero (pow_ne_zero _ (square_pos h).ne') ha

theorem gap_continuous (F : Field) (a : ℝ) : Continuous (fun z : Point × Point => gap F a z.1 z.2) := by
  unfold gap growth square inner₂ jac half Quad.slope Field.trace Field.eval Quad.dx Quad.dy Quad.eval
  fun_prop

theorem normal_trace (F : Field) (m d v : Point) (h : inner₂ d v = 0) :
    square v * inner₂ d (jac F m d) + square d * inner₂ v (jac F m v) =
      square d * square v * F.trace m := by
  simp only [square,inner₂,jac,Quad.slope,Field.trace] at h ⊢
  linear_combination ((F.P.dx m-F.Q.dy m)*(d.1*v.1-d.2*v.2) +
    (F.P.dy m+F.Q.dx m)*(d.1*v.2+d.2*v.1)) * h

theorem normal_velocity (F : Field) (x y : Point) (h : inner₂ (y-x) (F.eval y) = 0) :
    inner₂ (y-x) (F.eval x) = -inner₂ (y-x) (jac F (half y x) (y-x)) := by
  have he : jac F (half y x) (y-x) = F.eval y - F.eval x :=
    Prod.ext (half_slope F.P y x) (half_slope F.Q y x)
  rw [he]
  simp only [inner₂,Prod.fst_sub,Prod.snd_sub] at h ⊢
  linear_combination h

theorem stationary_gap (hne : y ≠ x)
    (ht : growth F a x * square (y-x) - square (F.eval x) * inner₂ (y-x) (F.eval x) = 0)
    (hs : inner₂ (y-x) (F.eval y) = 0) : gap F a x y = 0 := by
  rw [normal_velocity F x y hs] at ht
  have he := normal_trace F (half y x) (y-x) (F.eval y) hs
  apply mul_left_cancel₀ (square_pos (sub_ne_zero.mpr hne)).ne'
  rw [gap]
  linear_combination square (F.eval y)*ht - square (F.eval x)*he

end Isolation

end PositiveCycles.Examples
