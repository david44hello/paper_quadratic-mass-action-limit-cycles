/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Coordinates
public import PositiveCycles.Rotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Linear combinations of the output coordinates

Evaluation and both partial derivatives are linear on the coefficient
vectors. This includes all lower-degree cases.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

def mix (a b : ℝ) (P Q : Quad) := quadOfCoeffs (a • P.coeffs + b • Q.coeffs)

theorem mix_eval (a b : ℝ) (P Q : Quad) (z : Point) :
    (mix a b P Q).eval z = a * P.eval z + b * Q.eval z := by
  simp [mix, quadOfCoeffs, Quad.coeffs, Quad.eval]
  ring

theorem mix_dx (a b : ℝ) (P Q : Quad) (z : Point) :
    (mix a b P Q).dx z = a * P.dx z + b * Q.dx z := by
  simp [mix, quadOfCoeffs, Quad.coeffs, Quad.dx]
  ring

theorem mix_dy (a b : ℝ) (P Q : Quad) (z : Point) :
    (mix a b P Q).dy z = a * P.dy z + b * Q.dy z := by
  simp [mix, quadOfCoeffs, Quad.coeffs, Quad.dy]
  ring

theorem mixed_det (a b : ℝ) (P Q : Quad) (z : Point) :
    Field.det ⟨mix a b P Q.negate, mix a b Q P⟩ z =
      (a^2+b^2) * Field.det ⟨P,Q⟩ z := by
  have hx : Q.negate.dx z = -Q.dx z := by simp [Quad.negate,Quad.dx]; ring
  have hy : Q.negate.dy z = -Q.dy z := by simp [Quad.negate,Quad.dy]; ring
  simp only [Field.det, mix_dx, mix_dy, hx, hy]
  ring

theorem continuous_spin : Continuous spin := by
  have he : ∀ g : Field, (spin g).coeffs = (-g.coeffs.2, g.coeffs.1) := by
    intro g
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  apply continuous_induced_rng.mpr
  rw [show Field.coeffs ∘ spin = fun g => (-g.coeffs.2, g.coeffs.1) from funext he]
  exact coeffs_continuous.snd.neg.prodMk coeffs_continuous.fst

end Coverage
end PositiveCycles
