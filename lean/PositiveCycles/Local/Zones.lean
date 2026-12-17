/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Signs of the adjusted trace in the three ranges of initial radii -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

def tight (s : ℝ) := Icc (49/50*s^2) (51/50*s^2)

variable {s t u : ℝ} {z : Point}

theorem lower_first (hu : 0 < u) (hh : u ≤ 2/10^120) :
    0 < below (7/5) (8/5) u := by
  unfold below
  linarith only [eps_pos,hu,pow_pos hu 3,mul_le_mul_of_nonneg_right hh hu.le]

theorem upper_middle (hl : 1/(2*10^120) ≤ u) (hh : u ≤ 2/10^30) :
    above (12/5) (13/5) u < 0 := by
  unfold above ε
  linarith only [hl,sq_nonneg u,mul_le_mul_of_nonneg_right hh (sq_nonneg u)]

theorem lower_last (hl : 1/(2*10^30) ≤ u) : 0 < below (17/5) (18/5) u := by
  have hu := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/(2*10^30)) hl
  unfold below
  linarith only [eps_pos,hu,pow_pos hu 3,mul_le_mul_of_nonneg_right hl hu.le]

theorem tight_weight (hs : s ∈ starts) (ht : ρ z ∈ tight s) {a b c : ℝ}
    (hc : 0 ≤ c) (hl : a ≤ c*(49/50)) (hh : c*(51/50) ≤ b) :
    c/s^2 * ρ z ∈ Icc a b := by
  have hp := sq_pos_of_pos hs.1
  rw [div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hl hp.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht.1 hc)
  · rw [div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left ht.2 hc).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hp.le)

theorem tight_upper (hs : s ∈ starts) (ht : ρ z ∈ tight s) : ρ z ≤ 5/10^12 := by
  linarith only [ht.2,pow_le_pow_left₀ hs.1.le hs.2.le 2]

theorem first (hs : s ∈ starts) (hh : s ≤ 1/10^60) (ht : ρ z ∈ tight s) :
    0 < adjusted ((3/2)/s^2) z := by
  have hv := tight_weight hs ht (a := 7/5) (b := 8/5) (c := 3/2)
    (by norm_num) (by norm_num) (by norm_num)
  have he := estimate (by positivity) (tight_upper hs ht) hv (by norm_num)
  exact (lower_first (by linarith only [ht.1,sq_pos_of_pos hs.1])
    (by linarith only [ht.2,pow_le_pow_left₀ hs.1.le hh 2])).trans_le he.1

theorem middle (hs : s ∈ starts) (hl : 1/10^60 ≤ s) (hh : s ≤ 1/10^15) (ht : ρ z ∈ tight s) :
    adjusted ((5/2)/s^2) z < 0 := by
  have hv := tight_weight hs ht (a := 12/5) (b := 13/5) (c := 5/2)
    (by norm_num) (by norm_num) (by norm_num)
  have he := estimate (by positivity) (tight_upper hs ht) hv (by norm_num)
  exact he.2.trans_lt (upper_middle
    (by linarith only [ht.1,pow_le_pow_left₀ (by norm_num) hl 2])
    (by linarith only [ht.2,pow_le_pow_left₀ hs.1.le hh 2]))

theorem last (hs : s ∈ starts) (hl : 1/10^15 ≤ s) (ht : ρ z ∈ tight s) :
    0 < adjusted ((7/2)/s^2) z := by
  have hv := tight_weight hs ht (a := 17/5) (b := 18/5) (c := 7/2)
    (by norm_num) (by norm_num) (by norm_num)
  have he := estimate (by positivity) (tight_upper hs ht) hv (by norm_num)
  exact (lower_last (by linarith only [ht.1,pow_le_pow_left₀ (by norm_num) hl 2])).trans_le he.1

end Charts.Local
end PositiveCycles
