/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.OutputLinear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Rotations of the two components of the vector field

Every constant output rotation preserves the zero set and the determinant
of the linearization at each point. The derivative in angle at zero is
the quarter turn of the field.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real

def rotated (θ : ℝ) (f : Field) :=
  ofCoeffs (Real.cos θ • f.coeffs + Real.sin θ • (spin f).coeffs)

theorem rotated_eval (θ : ℝ) (f : Field) (z : Point) :
    (rotated θ f).eval z =
      (Real.cos θ*(f.eval z).1 - Real.sin θ*(f.eval z).2,
       Real.sin θ*(f.eval z).1 + Real.cos θ*(f.eval z).2) := by
  change ((mix (cos θ) (sin θ) f.P f.Q.negate).eval z,
    (mix (cos θ) (sin θ) f.Q f.P).eval z) = _
  have he : f.Q.negate.eval z = -f.Q.eval z := congrArg Prod.fst (spin_eval f z)
  rw [mix_eval,mix_eval,he]
  simp only [Field.eval, mul_neg, sub_eq_add_neg, add_comm]

theorem rotated_zero (f : Field) : rotated 0 f = f := by
  simp [rotated, ofCoeffs_coeffs]

theorem rotated_equilibrium (θ : ℝ) (f : Field) (z : Point) :
    Equilibrium (rotated θ f) z ↔ Equilibrium f z := by
  rw [Equilibrium, rotated_eval, Equilibrium]
  have ht : cos θ ^ 2 + sin θ ^ 2 = 1 := by rw [add_comm, sin_sq_add_cos_sq]
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero] at hx hy
    apply Prod.ext
    · change (f.eval z).1 = 0
      linear_combination cos θ * hx + sin θ * hy - (f.eval z).1 * ht
    · change (f.eval z).2 = 0
      linear_combination -(sin θ) * hx + cos θ * hy - (f.eval z).2 * ht
  · intro h
    simp [h]

theorem rotated_det (θ : ℝ) (f : Field) (z : Point) :
    (rotated θ f).det z = f.det z := by
  change Field.det ⟨mix (cos θ) (sin θ) f.P f.Q.negate, mix (cos θ) (sin θ) f.Q f.P⟩ z = _
  rw [mixed_det,add_comm, sin_sq_add_cos_sq, one_mul]

theorem rotated_variation (f : Field) :
    HasDerivAt (fun θ => (rotated θ f).coeffs) (spin f).coeffs 0 := by
  simp only [rotated, coeffs_ofCoeffs]
  simpa only [Pi.add_apply, sin_zero, cos_zero, neg_zero, zero_smul, zero_add, one_smul] using!
    ((Real.hasDerivAt_cos 0).smul_const f.coeffs).add
    ((Real.hasDerivAt_sin 0).smul_const (spin f).coeffs)

theorem rotated_cross (f : Field) (z : Point) :
    cross (f.eval z) ((spin f).eval z) = (f.eval z).1^2 + (f.eval z).2^2 := by
  rw [spin_eval]
  simp only [PositiveCycles.cross]
  ring

theorem continuous_rotated (θ : ℝ) : Continuous (rotated θ) :=
  continuous_ofCoeffs.comp (((continuous_const (y := cos θ)).smul coeffs_continuous).add
    ((continuous_const (y := sin θ)).smul (coeffs_continuous.comp continuous_spin)))

theorem angle_limit (f : Field) : Tendsto (fun θ => rotated θ f) (𝓝 0) (𝓝 f) := by
  have h := continuous_ofCoeffs.continuousAt.tendsto.comp (rotated_variation f).continuousAt.tendsto
  simpa only [Function.comp_def, ofCoeffs_coeffs, rotated_zero] using h

variable {f : Field}

theorem rotated_four (θ : ℝ) (hs : FourSimple f) : FourSimple (rotated θ f) := by
  obtain ⟨⟨E,hE,he⟩,hd⟩ := hs
  refine ⟨⟨E,hE,fun z => (rotated_equilibrium θ f z).trans (he z)⟩,?_⟩
  intro z hz
  rw [rotated_det]
  exact hd _ ((rotated_equilibrium θ f z).mp hz)

theorem rotated_approximation (θ : ℝ) {g : ℕ → Field}
    (ht : Tendsto g atTop (𝓝 f)) (hs : ∀ᶠ j in atTop, FourSimple (g j)) :
    Tendsto (fun j => rotated θ (g j)) atTop (𝓝 (rotated θ f)) ∧
      ∀ᶠ j in atTop, FourSimple (rotated θ (g j)) := by
  exact ⟨((continuous_rotated θ).tendsto f).comp ht, hs.mono (fun _ h => rotated_four θ h)⟩

end Coverage
end PositiveCycles
