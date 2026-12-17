/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Remainder
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational upper and lower bounds for the energy derivative -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

theorem k4_eq : K4 = 2/10^52 := by norm_num [K4]

theorem k6_mem : -(4/10^11) ≤ K6 ∧ K6 ≤ -(3/10^11) := by norm_num [K6]

theorem k8_mem : 8000 ≤ K8 ∧ K8 ≤ 10000 := by norm_num [K8]

theorem radius (z : Point) : 0 ≤ ρ z := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem coordinates {z : Point} {r : ℝ} (hr : 0 ≤ r) (hz : ρ z ≤ r^2) :
    |z.1| ≤ r ∧ |z.2| ≤ r := by
  unfold ρ R at hz
  exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg z.2]) hr,
    abs_le_of_sq_le_sq (by linarith [sq_nonneg z.1]) hr⟩

def lower (l h : ℝ) := -ε + 2/10^52*l - 4/10^11*h^2 + 8000*l^3 - (10^13*h^4 + ε/100)
def upper (l h : ℝ) := -ε + 2/10^52*h - 3/10^11*l^2 + 10000*h^3 + (10^13*h^4 + ε/100)

theorem rate_error {z : Point} (hz : ρ z ≤ (1/10^5)^2) :
    |error z.1 z.2| ≤ 10^13*(ρ z)^5 + ε*ρ z/100 := by
  let r := Real.sqrt (ρ z)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = ρ z := Real.sq_sqrt (radius _)
  obtain ⟨hx,hy⟩ := coordinates hr he.ge
  have h := remainder hx hy ((sq_le_sq₀ hr (by norm_num : (0:ℝ) ≤ 1/10^5)).mp (he.trans_le hz))
  rwa [show r^10 = (ρ z)^5 by rw [← he]; ring,he] at h

theorem enclose {z : Point} {l h : ℝ} (hl : 0 ≤ l) (hh : h ≤ (1/10^5)^2)
    (hz : ρ z ∈ Icc l h) : lower l h * ρ z ≤ rate z ∧ rate z ≤ upper l h * ρ z := by
  have hs := radius z
  have hl₂ := pow_le_pow_left₀ hl hz.1 2
  have hh₂ := pow_le_pow_left₀ hs hz.2 2
  have hl₃ := pow_le_pow_left₀ hl hz.1 3
  have hh₃ := pow_le_pow_left₀ hs hz.2 3
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hz.2 4) hs
  have h₆ := mul_le_mul_of_nonneg_right k6_mem.1 (pow_nonneg hs 3)
  have h₆' := mul_le_mul_of_nonneg_right k6_mem.2 (pow_nonneg hs 3)
  have h₈ := mul_le_mul_of_nonneg_right k8_mem.1 (pow_nonneg hs 4)
  have h₈' := mul_le_mul_of_nonneg_right k8_mem.2 (pow_nonneg hs 4)
  obtain ⟨hm,hp⟩ := abs_le.mp (rate_error (hz.2.trans hh))
  unfold lower upper rate radial
  rw [k4_eq]
  constructor
  · linarith only [hm,h₆,h₈,he,mul_le_mul_of_nonneg_right hz.1 hs,
      mul_le_mul_of_nonneg_right hh₂ hs,mul_le_mul_of_nonneg_right hl₃ hs]
  · linarith only [hp,h₆',h₈',he,mul_le_mul_of_nonneg_right hz.2 hs,
      mul_le_mul_of_nonneg_right hl₂ hs,mul_le_mul_of_nonneg_right hh₃ hs]

end Charts.Small
end PositiveCycles
