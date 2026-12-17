/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Perturbation
public import PositiveCycles.Targets

/-! # The bounds on the minimum number of reactions -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

def SeparatedCycles (G : Field) : Prop :=
  ∃ S T : Orbit, S ≠ T ∧ PositiveCycle G S ∧ PositiveCycle G T ∧
    Disjoint {z | Inside S z} {z | Inside T z}

def counts : Set ℕ :=
  {n | ∃ N : Network, N.length = n ∧ Admissible N ∧ SmallProducts N ∧
    DistinctSteps N ∧ SeparatedCycles (massAction N)}

end PositiveCycles.Examples
