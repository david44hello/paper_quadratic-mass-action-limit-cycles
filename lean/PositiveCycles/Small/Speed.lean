/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Tests
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A small relative change of radius and near-unit angular speed -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Real Examples.Bounds

def disk := {z : Point | ρ z ≤ (1/10^5)^2}
def dρ (z : Point) := 2*z.1*(song.field.eval z).1 + 2*z.2*(song.field.eval z).2
def speed (z : Point) := cross z (song.field.eval z) / ρ z

theorem continuous_ρ : Continuous ρ := by unfold ρ R; fun_prop

theorem radial_motion {γ : ℝ → Point} {t : ℝ} (hd : HasDerivAt γ (song.field.eval (γ t)) t) :
    HasDerivAt (ρ ∘ γ) (dρ (γ t)) t := by
  simpa [dρ] using! ((Examples.vel_fst hd).pow 2).add ((Examples.vel_snd hd).pow 2)

theorem correction {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1/10^5) :
    |P x y-ε*x| ≤ 17/10^5*r ∧ |Q x y| ≤ 27/10^5*r := by
  have h := (abs_nonneg _).trans hx
  have he : |ε| ≤ 1/10^5 := by norm_num [ε]
  constructor
  · exact (sub (p_bound hx hy) (mul he hx)).trans (by linarith [mul_le_mul_of_nonneg_right hr h])
  · exact (q_bound hx hy).trans (by linarith [mul_le_mul_of_nonneg_right hr h])

theorem speed_error {z : Point} (hz : z ∈ disk) :
    |dρ z| ≤ ρ z/1000 ∧ |cross z (song.field.eval z) - ρ z| ≤ ρ z/1000 := by
  let r := sqrt (ρ z)
  have hr : 0 ≤ r := sqrt_nonneg _
  have he : r^2 = ρ z := sq_sqrt (radius _)
  have hr' : r ≤ 1/10^5 := (sq_le_sq₀ hr (by norm_num : (0:ℝ) ≤ 1/10^5)).mp (he.trans_le hz)
  obtain ⟨hx,hy⟩ := coordinates hr he.ge
  obtain ⟨hp,hq⟩ := correction hx hy hr'
  have hf := field z.1 z.2
  rw [Prod.mk.eta] at hf
  constructor
  · rw [show dρ z = 2*(z.1*(P z.1 z.2-ε*z.1)+z.2*Q z.1 z.2) by rw [dρ,hf]; dsimp; ring]
    refine (mul (show |(2:ℝ)| ≤ 2 by norm_num) (add (mul hx hp) (mul hy hq))).trans ?_
    linarith only [he,sq_nonneg r]
  · rw [show cross z (song.field.eval z) - ρ z = z.1*Q z.1 z.2-z.2*(P z.1 z.2-ε*z.1) by
      rw [cross,hf,ρ,R]; dsimp; ring]
    exact (sub (mul hx hq) (mul hy hp)).trans (by linarith only [he,sq_nonneg r])

theorem angular_speed {z : Point} (hz : z ∈ disk) (hp : 0 < ρ z) :
    99/100 ≤ speed z ∧ speed z ≤ 101/100 := by
  rw [speed,le_div_iff₀ hp,div_le_iff₀ hp]
  obtain ⟨ha,hb⟩ := abs_le.mp (speed_error hz).2
  constructor <;> linarith

end Charts.Small
end PositiveCycles
