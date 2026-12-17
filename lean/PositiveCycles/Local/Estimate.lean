/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Correction by a constant multiple of the energy derivative -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

def adjusted (k : ℝ) (z : Point) := corrected z - k*rate z

def target (v u : ℝ) :=
  (v-1)*ε + (J2-v*K4)*u + (J4-v*K6)*u^2 + (J6-v*K8)*u^3

def below (a b u : ℝ) :=
  (a-11/10)*ε + (4-2*b)/10^52*u + (39*a-120)/10^12*u^2 + (34500-9000*b)*u^3

def above (a b u : ℝ) :=
  (b-9/10)*ε + (4-2*a)/10^52*u + (40*b-118)/10^12*u^2 + (36500-8000*a)*u^3

variable {k a b v : ℝ} {z : Point}

theorem adjusted_identity (k : ℝ) (z : Point) :
    adjusted k z - target (k*ρ z) (ρ z) = rest z.1 z.2 - k*error z.1 z.2 := by
  unfold adjusted corrected average rate radial target
  ring

theorem adjusted_bound (hk : 0 ≤ k) (hz : ρ z ≤ 5/10^12) (hv : k*ρ z ≤ 4) :
    |adjusted k z - target (k*ρ z) (ρ z)| ≤ ε/10 + 500*(ρ z)^3 := by
  have hs := radius z
  have he : z ∈ disk := hz.trans (by norm_num)
  rw [adjusted_identity]
  refine (Examples.Bounds.sub (corrected_error he)
    (Examples.Bounds.mul (abs_of_nonneg hk).le (rate_error he))).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hz (pow_nonneg hs 3)
  have h₂ := mul_le_mul_of_nonneg_right hv (pow_nonneg hs 4)
  have h₃ := mul_le_mul_of_nonneg_right hv eps_pos.le
  linarith only [h₁,h₂,h₃,eps_pos,pow_nonneg hs 3]

theorem estimate (hk : 0 ≤ k) (hz : ρ z ≤ 5/10^12) (hv : k*ρ z ∈ Icc a b)
    (hb : b ≤ 4) : below a b (ρ z) ≤ adjusted k z ∧ adjusted k z ≤ above a b (ρ z) := by
  have hu := radius z
  have h₀ := mul_nonneg hk hu
  have h₁ := mul_le_mul_of_nonneg_right hv.1 eps_pos.le
  have h₂ := mul_le_mul_of_nonneg_right hv.2 eps_pos.le
  have h₃ := mul_le_mul_of_nonneg_right hv.1 hu
  have h₄ := mul_le_mul_of_nonneg_right hv.2 hu
  have h₅ : (39*a-120)/10^12 ≤ J4-k*ρ z*K6 := by
    linarith only [j4_mem.1,mul_le_mul_of_nonneg_left k6_upper h₀,hv.1]
  have h₆ : J4-k*ρ z*K6 ≤ (40*b-118)/10^12 := by
    linarith only [j4_mem.2,mul_le_mul_of_nonneg_left k6_mem.1 h₀,hv.2]
  have h₇ : 35000-9000*b ≤ J6-k*ρ z*K8 := by
    linarith only [j6_mem.1,mul_le_mul_of_nonneg_left k8_upper h₀,hv.2]
  have h₈ : J6-k*ρ z*K8 ≤ 36000-8000*a := by
    linarith only [j6_mem.2,mul_le_mul_of_nonneg_left k8_mem.1 h₀,hv.1]
  have he := adjusted_bound hk hz (hv.2.trans hb)
  rw [target,j2_eq,k4_eq] at he
  unfold below above
  constructor
  · linarith only [(abs_le.mp he).1,h₁,h₄,mul_le_mul_of_nonneg_right h₅ (sq_nonneg (ρ z)),
      mul_le_mul_of_nonneg_right h₇ (pow_nonneg hu 3)]
  · linarith only [(abs_le.mp he).2,h₂,h₃,mul_le_mul_of_nonneg_right h₆ (sq_nonneg (ρ z)),
      mul_le_mul_of_nonneg_right h₈ (pow_nonneg hu 3)]

end Charts.Local
end PositiveCycles
