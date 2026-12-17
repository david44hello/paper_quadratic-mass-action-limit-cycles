/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.LiftAngle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # An upward crossing and one full turn

The positive real ray meets the loop only at its common start and end.
The imaginary coordinate changes sign upwards there. The angle lift
therefore has increment exactly two pi.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Slices

def OneTurn (u : ℝ → ℂ) (T : ℝ) : Prop :=
  ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, Complex.exp (g t) = u t) ∧
    g T = g 0 + (2*Real.pi:ℂ)*Complex.I

theorem turn_of_crossing {u : ℝ → ℂ} {T : ℝ} (ht : 0 < T)
    (hc : Continuous u) (hn : ∀ t, u t ≠ 0)
    (he : u T = u 0) (hr : 0 < (u 0).re) (hi : (u 0).im = 0)
    (hu : Up (fun t => (u t).im) 0) (hv : Up (fun t => (u t).im) T)
    (ho : ∀ t ∈ Ioo 0 T, 0 < (u t).re → (u t).im = 0 → False) :
    OneTurn u T := by
  obtain ⟨g, hg, hz, eg⟩ := lift_from_ray hc hn hr hi
  obtain ⟨n, hT⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (g T) = Complex.exp (g 0) by rw [eg, eg, he])
  have hc' := Complex.continuous_im.comp hg
  have h₀ : Up (fun t => (g t).im) 0 := by
    refine transfer_angle hu hc' hz fun t => ⟨_, exp_pos (g t).re, ?_⟩
    rw [← eg, Complex.exp_im]
  have h₁ : Up (fun t => (g t).im - (g T).im) T := by
    refine transfer_angle hv (hc'.sub continuous_const) (sub_self _) fun t =>
      ⟨_, mul_pos (exp_pos (g t - g T).re) hr, ?_⟩
    have e : u t = Complex.exp (g t - g T) * u 0 := by
      rw [Complex.exp_sub, eg, eg, he, div_mul_cancel₀ _ (hn 0)]
    rw [e, Complex.mul_im, hi, Complex.exp_im, Complex.sub_im]
    ring
  have hf := one_angle ht hc' hz h₀ h₁ (by
    intro t ht' ha
    change (g t).im = 0 ∨ (g t).im = 2*π at ha
    apply ho t ht' <;> rw [← eg] <;> rcases ha with h | h <;>
      simp [Complex.exp_re, Complex.exp_im, h, exp_pos])
  have hp : (g T).im = (n : ℝ) * (2*π) := by rw [hT]; simp [hz]
  change (g T).im ∈ Ioc 0 (2*π) at hf
  rw [hp] at hf
  have hpos : (0:ℝ) < n := pos_of_mul_pos_left hf.1 two_pi_pos.le
  have hle : (n:ℝ) ≤ 1 := (mul_le_mul_iff_left₀ two_pi_pos).mp (by simpa using hf.2)
  have hn' : (0:ℤ) < n := by exact_mod_cast hpos
  have hn'' : n ≤ 1 := by exact_mod_cast hle
  refine ⟨g, hg.continuousOn, fun t _ => eg t, ?_⟩
  simpa [show n = 1 by omega] using hT

end Coverage
end PositiveCycles
