/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Algebra
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Complex.CoveringMap

/-! # Winding along the boundary of a coordinate triangle

Lift the field values on the three oriented segments through the complex exponential.
The third lift runs up the left edge, so it is subtracted at the final vertex.
The two lifts starting at the origin use the same principal logarithm.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Triangle
open scoped unitInterval
open Real

def value (f : Field) (p : Point) : ℂ := (f.P.eval p : ℂ) + (f.Q.eval p : ℂ) * Complex.I
def bottom (R : ℝ) (t : I) : Point := (R*t, 0)
def diagonal (R : ℝ) (t : I) : Point := (R, 0) + (t : ℝ) • (-R, R)
def left (R : ℝ) (t : I) : Point := (0, R*t)

/-- No zero on the three sides, including all vertices. -/
def Regular (f : Field) (R : ℝ) : Prop :=
  (∀ t, ¬ Equilibrium f (bottom R t)) ∧ (∀ t, ¬ Equilibrium f (diagonal R t)) ∧
    (∀ t, ¬ Equilibrium f (left R t))

/-- A branch of the logarithm of the field along a segment, with specified start. -/
def Branch (f : Field) (p : I → Point) (a : ℂ) (g : C(I, ℂ)) : Prop :=
  g 0 = a ∧ ∀ t, Complex.exp (g t) = value f (p t)

/-- The argument increment on the counterclockwise circuit is `2π n`. -/
def Winds (f : Field) (R : ℝ) (n : ℤ) : Prop :=
  ∃ b d l : C(I, ℂ),
    Branch f (bottom R) (Complex.log (value f 0)) b ∧
    Branch f (diagonal R) (b 1) d ∧
    Branch f (left R) (Complex.log (value f 0)) l ∧
    (d 1).im = (l 1).im + n * (2 * π)

end Triangle
end PositiveCycles
