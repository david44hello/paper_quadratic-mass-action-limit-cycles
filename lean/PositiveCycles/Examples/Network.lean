/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
public import Mathlib.RingTheory.Algebraic.Defs

/-! # Mass action and quadratic coefficients -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

structure Reaction where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  rate : ℝ

abbrev Network := List Reaction

def Admissible (N : Network) : Prop :=
  ∀ a ∈ N, 0 < a.rate ∧ a.i + a.j ≤ 2

def SmallProducts (N : Network) : Prop := ∀ a ∈ N, a.k + a.l ≤ 3

def DistinctSteps (N : Network) : Prop :=
  (N.map (fun a => (a.i,a.j,a.k,a.l))).Nodup ∧ ∀ a ∈ N, (a.i,a.j) ≠ (a.k,a.l)

def RationalRates (N : Network) : Prop :=
  ∀ a ∈ N, ∃ q : ℚ, a.rate = q

def AlgebraicRates (N : Network) : Prop :=
  ∀ a ∈ N, IsAlgebraic ℚ a.rate

def Reaction.dx (a : Reaction) : ℝ := a.rate * ((a.k : ℝ) - a.i)
def Reaction.dy (a : Reaction) : ℝ := a.rate * ((a.l : ℝ) - a.j)

def coeff (N : Network) (D : Reaction → ℝ) (i j : ℕ) : ℝ :=
  (N.map (fun a => if a.i = i ∧ a.j = j then D a else 0)).sum

def collect (N : Network) (D : Reaction → ℝ) : Quad :=
  ⟨coeff N D 0 0, coeff N D 1 0, coeff N D 0 1,
   coeff N D 2 0, coeff N D 1 1, coeff N D 0 2⟩

def massAction (N : Network) : Field := ⟨collect N Reaction.dx, collect N Reaction.dy⟩

def Kinetic (F : Field) : Prop :=
  0 ≤ F.P.c ∧ 0 ≤ F.P.y ∧ 0 ≤ F.P.yy ∧
  0 ≤ F.Q.c ∧ 0 ≤ F.Q.x ∧ 0 ≤ F.Q.xx

def contribution (a : Reaction) (z : Point) : Point :=
  (a.rate * z.1^a.i * z.2^a.j * ((a.k : ℝ) - a.i),
   a.rate * z.1^a.i * z.2^a.j * ((a.l : ℝ) - a.j))

end PositiveCycles.Examples
