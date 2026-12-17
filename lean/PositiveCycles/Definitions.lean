/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Ring.Periodic

/-! # Quadratic fields, signed faces and positive limit cycles -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

abbrev Point := ℝ × ℝ
abbrev Orbit := Set Point

/-- Coefficients in the order 1, x, y, x², xy, y². -/
structure Quad where
  c : ℝ
  x : ℝ
  y : ℝ
  xx : ℝ
  xy : ℝ
  yy : ℝ

def Quad.eval (q : Quad) (z : Point) : ℝ :=
  q.c + q.x * z.1 + q.y * z.2 + q.xx * z.1 ^ 2 + q.xy * z.1 * z.2 + q.yy * z.2 ^ 2

def Quad.dx (q : Quad) (z : Point) : ℝ := q.x + 2 * q.xx * z.1 + q.xy * z.2
def Quad.dy (q : Quad) (z : Point) : ℝ := q.y + q.xy * z.1 + 2 * q.yy * z.2

structure Field where
  P : Quad
  Q : Quad

def Field.eval (f : Field) (z : Point) : Point := (f.P.eval z, f.Q.eval z)

def Field.trace (f : Field) (z : Point) : ℝ := f.P.dx z + f.Q.dy z
def Field.det (f : Field) (z : Point) : ℝ :=
  f.P.dx z * f.Q.dy z - f.P.dy z * f.Q.dx z

def Quad.coeffs (q : Quad) : Fin 6 → ℝ := ![q.c, q.x, q.y, q.xx, q.xy, q.yy]

def Field.coeffs (f : Field) := (f.P.coeffs, f.Q.coeffs)

/-- The topology of coefficientwise convergence, including lower-degree fields. -/
instance : TopologicalSpace Field := TopologicalSpace.induced Field.coeffs inferInstance

def Positive (z : Point) : Prop := 0 < z.1 ∧ 0 < z.2

def Faces (f : Field) : Prop :=
  (∀ y : ℝ, 0 ≤ y → 0 ≤ f.P.eval (0, y)) ∧
  (∀ x : ℝ, 0 ≤ x → 0 ≤ f.Q.eval (x, 0))

def Equilibrium (f : Field) (z : Point) : Prop := f.eval z = 0

/-- A nonconstant periodic solution of the autonomous differential equation. -/
def PeriodicSolution (f : Field) (γ : ℝ → Point) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ (∀ t, HasDerivAt γ (f.eval (γ t)) t) ∧
    ∃ s t, γ s ≠ γ t

/-- Count images. Reparametrizations and multiple traversals give the same set. -/
def PeriodicOrbit (f : Field) (C : Orbit) : Prop :=
  ∃ (γ : ℝ → Point) (T : ℝ), PeriodicSolution f γ T ∧ range γ = C

/-- Isolation among periodic orbits in an open neighborhood of the image. -/
def LimitCycle (f : Field) (C : Orbit) : Prop :=
  PeriodicOrbit f C ∧ ∃ U : Set Point, IsOpen U ∧ C ⊆ U ∧
    ∀ D : Orbit, PeriodicOrbit f D → D ⊆ U → D = C

def PositiveCycle (f : Field) (C : Orbit) : Prop := LimitCycle f C ∧ ∀ z ∈ C, Positive z

/-- A point off the orbit in a bounded connected component of its complement. -/
def Inside (C : Orbit) (q : Point) : Prop :=
  q ∉ C ∧ ∃ R : ℝ, ∀ z ∈ connectedComponentIn Cᶜ q, ‖z‖ ≤ R

def Surrounds (f : Field) (C : Orbit) (q : Point) : Prop := Equilibrium f q ∧ Inside C q

def Nest (f : Field) (q : Point) : Set Orbit := {C | LimitCycle f C ∧ Surrounds f C q}
def PositiveNest (f : Field) (q : Point) : Set Orbit := {C | PositiveCycle f C ∧ Surrounds f C q}

def FourReal (f : Field) : Prop :=
  ∃ E : Finset Point, E.card = 4 ∧ ∀ z, Equilibrium f z ↔ z ∈ E

def FourSimple (f : Field) : Prop :=
  FourReal f ∧ ∀ z, Equilibrium f z → f.det z ≠ 0

end PositiveCycles
