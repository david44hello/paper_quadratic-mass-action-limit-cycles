/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Primitive
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # The analytic path equation in the full coefficient space -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

abbrev Data := Coords × Point × ℝ

def constant : ℝ →L[ℝ] ScalarPath := ContinuousLinearMap.const ℝ I
def start (x : Point) : Paths := (constant x.1,constant x.2)

def polynomial (c : Fin 6 → ℝ) (X : Paths) : ScalarPath :=
  constant (c 0) + c 1 • X.1 + c 2 • X.2 + c 3 • (X.1*X.1) +
    c 4 • (X.1*X.2) + c 5 • (X.2*X.2)

def rhs (c : Coords) (X : Paths) : Paths :=
  (primitive (polynomial c.1 X),primitive (polynomial c.2 X))

def equation (z : Data × Paths) : Paths :=
  z.2 - start z.1.2.1 - z.1.2.2 • rhs z.1.1 z.2

theorem read_poly (c : Fin 6 → ℝ) (X : Paths) (s : ℝ) :
    read (polynomial c X) s = (quadOfCoeffs c).eval (atTime X s) := by
  change c 0 + c 1 * read X.1 s + c 2 * read X.2 s + c 3 * (read X.1 s * read X.1 s) +
    c 4 * (read X.1 s * read X.2 s) + c 5 * (read X.2 s * read X.2 s) = _
  simp only [quadOfCoeffs,Quad.eval,atTime]
  ring

theorem smooth_poly :
    ContDiff ℝ ω (fun z : (Fin 6 → ℝ) × Paths => polynomial z.1 z.2) := by
  unfold polynomial
  fun_prop

theorem smooth_rhs : ContDiff ℝ ω (fun z : Coords × Paths => rhs z.1 z.2) := by
  unfold rhs polynomial
  fun_prop

theorem smooth_equation : ContDiff ℝ ω equation := by
  have hh := smooth_rhs.comp (show ContDiff ℝ ω (fun z : Data × Paths => (z.1.1,z.2)) by fun_prop)
  simp only [Function.comp_def] at hh
  unfold equation start
  fun_prop

theorem at_zero (c : Coords) (x : Point) : equation ((c,x,0),start x) = 0 := by
  simp [equation]

theorem inverse_at_zero (c : Coords) (x : Point) :
    (fderiv ℝ equation ((c,x,0),start x) ∘L .inr ℝ Data Paths).IsInvertible := by
  have he : (fun Y : Paths => equation ((c,x,0),Y)) = fun Y => Y - start x := by
    funext Y
    simp [equation]
  have hh := (smooth_equation.differentiable (by simp) ((c,x,0),start x)).hasFDerivAt.comp
    (start x) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (c,x,(0:ℝ)) (start x))
  rw [Function.comp_def,he] at hh
  have hi := hh.unique ((hasFDerivAt_id (𝕜 := ℝ) (start x)).sub_const (start x))
  exact ⟨ContinuousLinearEquiv.refl ℝ Paths,hi.symm⟩

end LocalFlow
end PositiveCycles
