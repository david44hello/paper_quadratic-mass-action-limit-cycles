/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.HighRows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial bounds for the two remainders -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

open Examples.Bounds

def lowError (X Y : ℝ) :=
  Z0 X Y + Z1 X Y + Z2 X Y + Z3 X Y + Z4 X Y + Z5 X Y

def highError (X Y : ℝ) :=
  Z6 X Y + Z7 X Y + Z8 X Y + Z9 X Y + Z10 X Y

variable {X Y r : ℝ}

theorem low_power (hr : 1/40000 ≤ r) {n : ℕ} (hn : n ≤ 6) :
    r^n ≤ 40000^(6-n)*r^6 := by
  have h := one_le_pow₀ (show 1 ≤ 40000*r by linarith) (n := 6-n)
  have hp : 0 ≤ r := by linarith
  calc
    r^n ≤ (40000*r)^(6-n)*r^n := le_mul_of_one_le_left (pow_nonneg hp _) h
    _ = 40000^(6-n)*r^6 := by rw [mul_pow,mul_assoc,← pow_add,Nat.sub_add_cancel hn]

theorem high_power (hr : 0 ≤ r) {n : ℕ} (hn : 6 ≤ n) (hm : n ≤ 10) :
    r^n ≤ r^6 + r^10 := by
  rcases le_total r 1 with h|h
  · exact (pow_le_pow_of_le_one hr h hn).trans (le_add_of_nonneg_right (pow_nonneg hr _))
  · exact (pow_le_pow_right₀ h hm).trans (le_add_of_nonneg_left (pow_nonneg hr _))

theorem low_bound (hx : |X| ≤ r) (hy : |Y| ≤ r) (hr : 1/40000 ≤ r) :
    |lowError X Y| ≤ 1/10^12*r^6 := by
  have h1 := add (boundZ0 hx hy) (boundZ1 hx hy)
  have h3 := add (add h1 (boundZ2 hx hy)) (boundZ3 hx hy)
  refine (add (add h3 (boundZ4 hx hy)) (boundZ5 hx hy)).trans ?_
  have h0 := low_power hr (show 0 ≤ 6 by decide)
  have ha := low_power hr (show 1 ≤ 6 by decide)
  have hb := low_power hr (show 2 ≤ 6 by decide)
  have hc := low_power hr (show 3 ≤ 6 by decide)
  have hd := low_power hr (show 4 ≤ 6 by decide)
  have he := low_power hr (show 5 ≤ 6 by decide)
  norm_num at h0 ha hb hc hd he ⊢
  linarith only [h0,ha,hb,hc,hd,he,show 0 ≤ r^6 by positivity]

theorem high_bound (hx : |X| ≤ r) (hy : |Y| ≤ r) :
    |highError X Y| ≤ 1/10^16*(r^6+r^10) := by
  have h7 := add (boundZ6 hx hy) (boundZ7 hx hy)
  have h9 := add (add h7 (boundZ8 hx hy)) (boundZ9 hx hy)
  refine (add h9 (boundZ10 hx hy)).trans ?_
  have hr := (abs_nonneg _).trans hx
  have h₇ := high_power hr (n := 7) (by decide) (by decide)
  have h₈ := high_power hr (n := 8) (by decide) (by decide)
  have h₉ := high_power hr (n := 9) (by decide) (by decide)
  linarith only [h₇,h₈,h₉,pow_nonneg hr 6,pow_nonneg hr 10]

end Charts.Origin
end PositiveCycles
