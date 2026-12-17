/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform estimates for the two small annuli -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Energy
open Examples.Bounds

variable {x y r : ℝ}

theorem remainder (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1/10^9) :
    |err x y| ≤ v/10*r^2 + 1/100*r^6 := by
  have hr0 := (abs_nonneg _).trans hx
  have hv : |v| ≤ v := (abs_of_pos box.2.1).le
  obtain ⟨hp,hq⟩ := nonlinear hx hy
  have h1 := H6.dir_bound hx hy hp hq
  have h2 := tail_bound hx hy (by linarith) (mul hv hx)
    (show |(0:ℝ)| ≤ v*r by rw [abs_zero]; exact mul_nonneg box.2.1.le hr0)
  have h3 := mul hv (add (add (mul (mul hv hx) hy) (mul hp hy)) (mul hx hq))
  refine (add (add h1 h2) h3).trans ?_
  have ha := mul_le_mul_of_nonneg_right cost6 (pow_nonneg hr0 7)
  have hb := mul_le_mul_of_nonneg_right hr (pow_nonneg hr0 6)
  have hc := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
  norm_num
  unfold v
  linarith only [ha,hb,hc,sq_nonneg r,pow_nonneg hr0 6]

def scale : ℝ := (1/10^9)^2

theorem positive (z : Point) : 0 ≤ r2 z := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem coord {z : Point} (hr : 0 ≤ r) (hz : r^2 = r2 z) : |z.1| ≤ r ∧ |z.2| ≤ r := by
  unfold r2 R at hz
  exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg z.2]) hr,
    abs_le_of_sq_le_sq (by linarith [sq_nonneg z.1]) hr⟩

theorem estimates {z : Point} (hz : r2 z ≤ scale) :
    9/10*r2 z ≤ E z ∧ E z ≤ 11/10*r2 z ∧
    (v*9/10 - u/2*r2 z + 9/100*(r2 z)^2)*r2 z ≤ rate z ∧
    rate z ≤ (v*11/10 - u/2*r2 z + 101/100*(r2 z)^2)*r2 z := by
  let r := Real.sqrt (r2 z)
  have hp : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = r2 z := Real.sq_sqrt (positive z)
  have hr : r ≤ 1/10^9 := (sq_le_sq₀ hp (by norm_num)).mp (he.trans_le hz)
  obtain ⟨hx,hy⟩ := coord hp he
  have h : |E z - r2 z| ≤ 1/10*r2 z := by
    refine (close hx hy (by linarith)).trans ?_
    rw [← he]
    unfold v
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg r),sq_nonneg r]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hb := remainder hx hy hr
  rw [show r^6 = (r2 z)^3 by rw [← he]; ring,he] at hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have hr3 := pow_nonneg (positive z) 3
  refine ⟨by linarith only [hl], by linarith only [hu], ?_, ?_⟩
  · unfold rate
    linarith only [h₁,mul_le_mul_of_nonneg_right sixth.1 hr3]
  · unfold rate
    linarith only [h₂,mul_le_mul_of_nonneg_right sixth.2 hr3]

end Energy

end Charts.Chen
end PositiveCycles
