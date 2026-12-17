/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Expansion
public import PositiveCycles.Examples.Majorants
public import PositiveCycles.ClassicalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # An explicit degree-ten error bound including both linear-trace contributions -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Examples.Bounds

variable {x y r : ℝ}

theorem p_bound (hx : |x| ≤ r) (hy : |y| ≤ r) : |P x y| ≤ 16*r^2 := by
  have h : |song.c| ≤ 5 := by rw [abs_le]; constructor <;> linarith [song_parameters.2.2.1,song_parameters.2.2.2]
  refine (add (add (mul (show |(-10:ℝ)| ≤ 10 by norm_num) (pow hx 2))
    (mul (mul h hx) hy)) (pow hy 2)).trans_eq ?_
  ring

theorem q_bound (hx : |x| ≤ r) (hy : |y| ≤ r) : |Q x y| ≤ 27*r^2 := by
  have h : |song.M| ≤ 26 := by rw [abs_le]; constructor <;> linarith [song_parameters.1,song_parameters.2.1]
  refine (sub (pow hx 2) (mul (mul h hx) hy)).trans_eq ?_
  ring

theorem part_dx (d : ℕ) (f : Piece (d+3)) {k : ℝ} (hk : f.cost ≤ k)
    (hk' : 0 ≤ k) (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1/10^5) :
    |f.dx x y| ≤ k*(1/10^5)^d*r^2 := by
  have hp := (abs_nonneg _).trans hx
  have he := (le_add_of_nonneg_right (abs_nonneg _)).trans (f.bound hx hy)
  apply he.trans
  rw [show d+3-1 = d+2 by omega,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hk (pow_le_pow_left₀ hp hr _)
    (pow_nonneg hp _) hk') (sq_nonneg _)

theorem tail_bound (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1/10^5) :
    |tailX x y| ≤ 201*r^2 := by
  have h3 := part_dx 0 H3 cost3 (by norm_num) hx hy hr
  have h4 := part_dx 1 H4 cost4 (by norm_num) hx hy hr
  have h5 := part_dx 2 H5 cost5 (by norm_num) hx hy hr
  have h6 := part_dx 3 H6 cost6 (by norm_num) hx hy hr
  have h7 := part_dx 4 H7 cost7 (by norm_num) hx hy hr
  have h8 := part_dx 5 H8 cost8 (by norm_num) hx hy hr
  have h9 := part_dx 6 H9 cost9 (by norm_num) hx hy hr
  refine (add (add (add (add (add (add h3 h4) h5) h6) h7) h8) h9).trans ?_
  linarith only [sq_nonneg r]

theorem remainder9 (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |H9.dir x y (P x y) (Q x y)| ≤ 10^13*r^10 := by
  have hr := (abs_nonneg _).trans hx
  have hp : |P x y| ≤ 27*r^2 := (p_bound hx hy).trans (by linarith [sq_nonneg r])
  refine (H9.dir_bound hx hy hp (q_bound hx hy)).trans ?_
  norm_num
  linarith only [mul_le_mul_of_nonneg_right cost9 (show 0 ≤ r^10 by positivity),
    show 0 ≤ r^10 by positivity]

theorem remainder (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1/10^5) :
    |error x y| ≤ 10^13*r^10 + ε*r^2/100 := by
  have hp := (abs_nonneg _).trans hx
  have hε : |ε| ≤ ε := (abs_of_pos eps_pos).le
  have he : ε ≤ 1/10^5 := by norm_num [ε]
  have hsmall := sub (sub (add (mul (p_bound hx hy) hy) (mul hx (q_bound hx hy)))
    (mul (mul (hε.trans he) hx) hy)) (mul hx (tail_bound hx hy hr))
  refine (add (remainder9 hx hy) (mul hε hsmall)).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ eps_pos.le
  linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg r),sq_nonneg r]

end Charts.Small
end PositiveCycles
