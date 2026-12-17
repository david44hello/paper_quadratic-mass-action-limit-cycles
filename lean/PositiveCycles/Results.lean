/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Direct
public import PositiveCycles.Examples.WholePlane

/-! # The network corollary and the rational example

The two parts of Corollary B use finite witnesses for the supremum.
For the eleven-reaction example the coefficient certificate and the
global count refer to the same list of reactions.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

/-- Corollary B. Three positive cycles force a common enclosed
equilibrium. The four-cycle threshold is equivalent to a witness
in a single nest. There is no product size restriction. -/
theorem corollary_B_full :
    (∀ N : Network, Admissible N → AtLeast 3 {C | PositiveCycle (massAction N) C} →
      ∃ p, Equilibrium (massAction N) p ∧
        ∀ C, PositiveCycle (massAction N) C → Inside C p) ∧
    (4 ≤ S₂ ↔ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p)) :=
  ⟨corollary_B_direct,threshold_B_direct⟩

/-- Proposition C, eleven reactions. The rational network has two
positive hyperbolic cycles, repelling around (1,2) and attracting
around (2,3). They exhaust all limit cycles in the plane. -/
theorem eleven_full :
    ExactEleven ∧ ∃ S T : Orbit, S ≠ T ∧
      PositiveCycle (massAction eleven) S ∧ PositiveCycle (massAction eleven) T ∧
      Repelling (massAction eleven) S ∧ Attracting (massAction eleven) T ∧
      Surrounds (massAction eleven) S p ∧ Surrounds (massAction eleven) T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle (massAction eleven) D → D = S ∨ D = T :=
  ⟨eleven_exact,eleven_network_cycles_direct⟩

end PositiveCycles
