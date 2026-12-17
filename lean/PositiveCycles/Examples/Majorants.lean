/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Scaled
import Mathlib.Tactic.NormNum

/-! # Rational majorants for the normalized remainders -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Bounds
variable {x y r a b : ℝ}

theorem const (x : ℝ) : |x| ≤ |x| := le_rfl

theorem add (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

theorem sub (hx : |x| ≤ a) (hy : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add hx hy)

theorem neg (hx : |x| ≤ a) : |-x| ≤ a := (abs_neg x).trans_le hx

theorem mul (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem pow (hx : |x| ≤ a) (k : ℕ) : |x^k| ≤ a^k := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx _

theorem cubic_bound (hx : |x| ≤ 1) (hy : |y| ≤ 2) : |cubic x y| ≤ 54 := by
  refine (sub (sub (mul (const (-(32/3))) (pow hx 3)) (mul (mul (const 6) hx) (pow hy 2)))
    (mul (const (7/3)) (pow hy 3))).trans ?_
  norm_num

theorem quartic_bound (hx : |x| ≤ 1) (hy : |y| ≤ 2) : |quartic x y| ≤ 312 := by
  refine (add (add (add (mul (const 24) (pow hx 4)) (mul (mul (const 12) (pow hx 3)) hy))
    (mul (mul (const 30) hx) (pow hy 3))) (mul (const (3/2)) (pow hy 4))).trans ?_
  norm_num

theorem quadraticV_bound (hx : |x| ≤ 1) (hy : |y| ≤ 2) : |quadraticV x y| ≤ 56 := by
  refine (sub (add (neg (mul (const 8) (pow hx 2))) (mul (mul (const 12) hx) hy))
    (mul (const 6) (pow hy 2))).trans ?_
  norm_num

theorem fourthU_bound (hx : |x| ≤ 1) (hy : |y| ≤ 2) : |fourthU x y| ≤ 408 := by
  refine (add (add (mul (const 96) (pow hx 3)) (mul (mul (const 36) (pow hx 2)) hy))
    (mul (const 30) (pow hy 3))).trans ?_
  norm_num

theorem fourthV_bound (hx : |x| ≤ 1) (hy : |y| ≤ 2) : |fourthV x y| ≤ 420 := by
  refine (add (add (mul (const 12) (pow hx 3)) (mul (mul (const 90) hx) (pow hy 2)))
    (mul (const 6) (pow hy 3))).trans ?_
  norm_num

theorem energy_bound (hx : |x| ≤ 1) (hy : |y| ≤ 2) (hr : |r| ≤ R) :
    |errEnergy x y r| < 1/1000 := by
  refine (add (add (mul (const (μ/2)) (sub (pow hx 2) (mul hx hy)))
    (mul hr (cubic_bound hx hy))) (mul (pow hr 2) (quartic_bound hx hy))).trans_lt ?_
  norm_num [μ,R]

theorem radial_bound (hx : |x| ≤ 1) (hy : |y| ≤ 2) (hr : |r| ≤ R) :
    |errRadial x y r| < 1/1000 := by
  refine (add (add (mul (const μ) (sub (pow hx 2) (mul hx hy)))
    (mul (mul (const 3) hr) (cubic_bound hx hy)))
    (mul (mul (const 4) (pow hr 2)) (quartic_bound hx hy))).trans_lt ?_
  norm_num [μ,R]

theorem rate_bound (hx : |x| ≤ 1) (hy : |y| ≤ 2) (hr : |r| ≤ R) :
    |errRate x y r| < μ/20 := by
  have hv := fourthV_bound hx hy
  have hq := quadraticV_bound hx hy
  have h₁ := mul (pow hr 3) (add (mul (fourthU_bound hx hy) (pow hy 2)) (mul hv hq))
  have h₂ := mul (mul (const μ) hr)
    (sub (sub (mul (sub hx (mul (const (1/2)) hy)) (pow hy 2)) (mul (mul (const (1/2)) hx) hq))
      (mul (mul (mul (const 2) hx) hy) (sub hx hy)))
  have h₃ := add (add (mul (const (-(μ/2))) hx)
    (mul hr (sub (neg (mul (mul (const 12) hx) hy)) (mul (const 7) (pow hy 2)))))
    (mul (pow hr 2) hv)
  refine (add (add h₁ h₂) (mul (mul (mul (const μ) h₃) (sub hx hy))
    (sub (const 1) (mul (mul (const 2) hr) hx)))).trans_lt ?_
  norm_num [μ,R]

theorem angular_bound (hx : |x| ≤ 1) (hy : |y| ≤ 2) (hr : |r| ≤ R) :
    |errAngular x y r| < 1/100 := by
  refine (add (mul hr (sub (mul hx (quadraticV_bound hx hy)) (pow hy 3)))
    (mul (mul (mul (const μ) hx) (sub hx hy)) (sub (const 1) (mul (mul (const 2) hr) hx)))).trans_lt ?_
  norm_num [μ,R]

theorem div_bound (hx : |x| ≤ R) (hy : |y| ≤ 2*R) :
    |modifiedDiv x y + μ - 48*rSq x y| < μ/20 := by
  rw [divergence_identity]
  refine (sub (mul (const μ)
    (sub (add (add (mul (const (-4)) hx) (mul (const 6) hy)) (mul (const 12) (pow hx 2)))
      (mul (mul (const 12) hx) hy))) (mul (mul (const 72) hx) (pow hy 2))).trans_lt ?_
  norm_num [μ,R]

end Bounds

end PositiveCycles.Examples
