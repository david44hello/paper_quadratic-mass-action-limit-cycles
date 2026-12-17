/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local.Divergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit bounds for the corrected divergence -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

open Examples.Bounds

variable {x y r : ℝ}

theorem part_bound (n : ℕ) (f : Piece (n+1)) {k : ℝ} (hk : f.cost ≤ k)
    (hk' : 0 ≤ k) (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1/10^5) :
    |f.dx x y| ≤ k*(1/10^5)^n := by
  have hh := (le_add_of_nonneg_right (abs_nonneg _)).trans (f.bound hx hy)
  exact hh.trans (mul_le_mul hk (pow_le_pow_left₀ ((abs_nonneg _).trans hx) hr _)
    (pow_nonneg ((abs_nonneg _).trans hx) _) hk')

theorem correction_bound (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1/10^5) :
    |correctionX x y| ≤ 52 := by
  have h1 := part_bound 0 D1 bound1 (by norm_num) hx hy hr
  have h2 := part_bound 1 D2 bound2 (by norm_num) hx hy hr
  have h3 := part_bound 2 D3 bound3 (by norm_num) hx hy hr
  have h4 := part_bound 3 D4 bound4 (by norm_num) hx hy hr
  have h5 := part_bound 4 D5 bound5 (by norm_num) hx hy hr
  have h6 := part_bound 5 D6 bound6 (by norm_num) hx hy hr
  have h7 := part_bound 6 D7 bound7 (by norm_num) hx hy hr
  refine (add (add (add (add (add (add h1 h2) h3) h4) h5) h6) h7).trans ?_
  norm_num

theorem rest_bound (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1/10^5) :
    |rest x y| ≤ 10^12*r^8 + ε/100 := by
  have h := (abs_nonneg _).trans hx
  have hp : |P x y| ≤ 27*r^2 := (p_bound hx hy).trans (by linarith [sq_nonneg r])
  have hh := D7.dir_bound hx hy hp (q_bound hx hy)
  have he := mul (mul (abs_of_pos eps_pos).le (hx.trans hr)) (correction_bound hx hy hr)
  refine (sub hh he).trans (add_le_add ?_ ?_)
  · norm_num
    linarith only [mul_le_mul_of_nonneg_right bound7 (show 0 ≤ r^8 by positivity),
      show 0 ≤ r^8 by positivity]
  · linarith only [eps_pos]

theorem corrected_error {z : Point} (hz : z ∈ disk) :
    |rest z.1 z.2| ≤ 10^12*(ρ z)^4 + ε/100 := by
  let r := Real.sqrt (ρ z)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = ρ z := Real.sq_sqrt (radius _)
  obtain ⟨hx,hy⟩ := Small.coordinates hr he.ge
  have h := rest_bound hx hy ((sq_le_sq₀ hr (by norm_num : (0:ℝ) ≤ 1/10^5)).mp (he.trans_le hz))
  rwa [show r^8 = (ρ z)^4 by rw [← he]; ring] at h

theorem j2_eq : J2 = 4/10^52 := by norm_num [J2]
theorem j4_mem : -(12/10^11) ≤ J4 ∧ J4 ≤ -(118/10^12) := by norm_num [J4]
theorem j6_mem : 35000 ≤ J6 ∧ J6 ≤ 36000 := by norm_num [J6]
theorem k6_upper : K6 ≤ -(39/10^12) := by norm_num [K6]
theorem k8_upper : K8 ≤ 9000 := by norm_num [K8]

end Charts.Local
end PositiveCycles
