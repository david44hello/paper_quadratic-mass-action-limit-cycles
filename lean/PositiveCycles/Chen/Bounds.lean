/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Rate
public import PositiveCycles.Examples.Majorants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the polynomial and its derivatives in a small disk -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Energy
open PositiveCycles.Charts.Small Examples.Bounds

variable {x y r a b w : ℝ}

theorem part {n : ℕ} {F : Piece n} (hn : 3 ≤ n) (hc : F.cost ≤ 5000)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1)
    (ha : |a| ≤ w) (hb : |b| ≤ w) :
    |F.dir x y a b| ≤ 5000*r^2*w := by
  have hp := (abs_nonneg _).trans hx
  refine (F.dir_bound hx hy ha hb).trans (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans ha))
  exact mul_le_mul hc (pow_le_pow_of_le_one hp hr (by omega)) (by positivity) (by norm_num)

theorem tail_bound (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1)
    (ha : |a| ≤ w) (hb : |b| ≤ w) : |tail x y a b| ≤ 20000*r^2*w := by
  have h3 := part (by decide) cost3 hx hy hr ha hb
  have h4 := part (by decide) cost4 hx hy hr ha hb
  have h5 := part (by decide) cost5 hx hy hr ha hb
  have h6 := part (by decide) cost6 hx hy hr ha hb
  exact (add (add (add h3 h4) h5) h6).trans_eq (by ring)

theorem term_bound {n : ℕ} {F : Piece n} (hn : 3 ≤ n) (hc : F.cost ≤ 5000)
    (he : ∀ x y, (n:ℝ)*F.val x y = F.dir x y x y)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1) : |F.val x y| ≤ 5000*r^3 := by
  have h := part hn hc hx hy hr hx hy
  rw [← he,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at h
  refine (le_mul_of_one_le_left (abs_nonneg _) ?_).trans (h.trans_eq (by ring))
  exact_mod_cast (show 1 ≤ n by omega)

theorem close (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1) :
    |value x y - R x y| ≤ v*r^2 + 20000*r^3 := by
  have hv : |v| ≤ v := (abs_of_pos box.2.1).le
  have h₂ := mul hv (mul hx hy)
  have h3 := term_bound (by decide) cost3 radial3 hx hy hr
  have h4 := term_bound (by decide) cost4 radial4 hx hy hr
  have h5 := term_bound (by decide) cost5 radial5 hx hy hr
  have h6 := term_bound (by decide) cost6 radial6 hx hy hr
  rw [show value x y - R x y = v*(x*y)+H3.val x y+H4.val x y+H5.val x y+H6.val x y by
    unfold value; ring]
  exact (add (add (add (add h₂ h3) h4) h5) h6).trans_eq (by ring)

theorem nonlinear (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |p x y| ≤ 5*r^2 ∧ |q x y| ≤ 5*r^2 := by
  have hc : |c| ≤ 1 := (abs_of_pos Shape.c_bounds.1).trans_le Shape.c_bounds.2.le
  constructor
  · refine (add (add (mul (const (-3)) (pow hx 2)) (mul (mul hc hx) hy)) (pow hy 2)).trans ?_
    norm_num
    exact le_of_eq (by ring)
  · refine (sub (mul (const (2/9)) (pow hx 2)) (mul (mul (const 3) hx) hy)).trans ?_
    norm_num
    linarith only [sq_nonneg r]

end Energy

end Charts.Chen
end PositiveCycles
