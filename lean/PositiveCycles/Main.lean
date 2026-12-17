/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Nests
public import PositiveCycles.TwoInputs
public import PositiveCycles.PlaneBounds

/-! # The distribution theorem and the four-cycle criterion

These implications separate the two plane-wide distribution bounds
from local return theory. The library proves all three ingredients in
`plane_bound`, `four_bound` and `return_theory`.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

theorem quadratic_theory (one : PlaneBound) (both : FourBound) : QuadraticTheory where
  unique _ _ h := (unique_focus h.1).1
  focus _ _ h := h.focus_direct.2
  atMostTwo _ _ _ _ := two_nests
  distribution := one
  four := both

theorem main_distribution (one : PlaneBound) (both : FourBound) (r : ReturnTheory)
    (f : Field) (hf : Faces f) : OneEach f :=
  distribution_of_returns (quadratic_theory one both) r f hf

theorem common_focus (one : PlaneBound) (both : FourBound) (r : ReturnTheory)
    (N : Network) (hN : Admissible N) (hn : AtLeast 3 {C | PositiveCycle (massAction N) C}) :
    ∃ p, Equilibrium (massAction N) p ∧ ∀ C, PositiveCycle (massAction N) C → Inside C p :=
  common_of_returns (quadratic_theory one both) r N hN hn

theorem four_in_one (one : PlaneBound) (both : FourBound) (r : ReturnTheory) :
    4 ≤ S₂ ↔ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p) :=
  four_of_returns (quadratic_theory one both) r

end PositiveCycles
