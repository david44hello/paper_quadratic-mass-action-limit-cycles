/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Inputs
public import PositiveCycles.Examples.Certificates
public import Mathlib.Data.ENat.Lattice

/-! # Distribution and count targets -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

/-- Keep the two indicated equilibria fixed during coefficientwise approximation. -/
def Approximable (f : Field) (p q : Point) : Prop :=
  f ∈ closure {g : Field | FourSimple g ∧ Equilibrium g p ∧ Equilibrium g q}

def Focus (f : Field) (p : Point) : Prop :=
  Equilibrium f p ∧ f.trace p ^ 2 < 4 * f.det p

def OneEach (f : Field) : Prop :=
  ∀ p q : Point, p ≠ q → (PositiveNest f p).Nonempty → (PositiveNest f q).Nonempty →
    (∃! C, C ∈ PositiveNest f p) ∧ (∃! C, C ∈ PositiveNest f q)

/-- Lower thresholds count distinct images even if the total is unbounded. -/
def AtLeast (n : ℕ) (S : Set Orbit) : Prop :=
  ∃ C : Fin n → Orbit, Function.Injective C ∧ ∀ i, C i ∈ S

def S₂ : ℕ∞ :=
  ⨆ n : ℕ, ⨆ (_ : ∃ N : Network, Admissible N ∧ AtLeast n {C | PositiveCycle (massAction N) C}),
    (n : ℕ∞)

end PositiveCycles
