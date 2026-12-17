/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Canonical
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The Cherkas coordinates and two circuits on each half-line -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

/- In the notation of Zegeling (2024), §4.2, with the original
negative quadratic leading coefficient kept throughout. -/
def W2 (f : Field) (x : ℝ) := -f.Q.xy*x^2 - f.Q.y*x + 1 + 2*f.Q.yy
def W4 (f : Field) (x : ℝ) :=
  -x^2*(f.Q.c + f.Q.x*x + f.Q.xx*x^2) + x*(f.Q.y + f.Q.xy*x) - f.Q.yy
def H (f : Field) (x : ℝ) := |x| ^ (-f.Q.yy-1)
def damp (f : Field) (x : ℝ) := W2 f x * H f x / x
def force (f : Field) (x : ℝ) := W4 f x * (H f x)^2 / x
def R (f : Field) (x : ℝ) :=
  f.Q.xy/(f.Q.yy-1)*x^2 + f.Q.y/f.Q.yy*x - (1+2*f.Q.yy)/(1+f.Q.yy)
def primitive (f : Field) (x : ℝ) := H f x * R f x

/-- A nonconstant periodic image for the standard Liénard system.
The abscissa stays on the same open half-line as a. -/
def Circuit (d g : ℝ → ℝ) (a : ℝ) (C : Orbit) : Prop :=
  ∃ (z : ℝ → Point) (T : ℝ), 0 < T ∧ Function.Periodic z T ∧ range z = C ∧
    (∀ t, 0 < a*(z t).1) ∧
    (∀ t, HasDerivAt z ((z t).2,-g (z t).1 - d (z t).1*(z t).2) t) ∧
    (∃ s t, (z s).1 ≠ (z t).1)

/-- The two images have no common point. -/
def Two (d g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ C D : Orbit, Circuit d g a C ∧ Circuit d g a D ∧ Disjoint C D

def Regular (f : Field) (p q : Point) : Prop :=
  Plane.Canonical f p q ∧ 0 < f.Q.xy ∧ f.trace p ≠ 0 ∧ f.trace q ≠ 0

def Comparison : Prop :=
  ∀ (f : Field) (p q : Point), Regular f p q →
    Two (damp f) (force f) p.1 → Two (damp f) (force f) q.1 → False

end Cherkas
end PositiveCycles
