/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Slices
public import PositiveCycles.Corollary

/-! # Distribution and its corollary using the proved transverse-cut theorem -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

/-- Theorem A, with the plane-wide quadratic facts and local return theory. -/
theorem distribution_of_returns (z : QuadraticTheory) (r : ReturnTheory)
    (f : Field) (hf : Faces f) : OneEach f :=
  distribution z jordan_slices r f hf

/-- Corollary B for all mass-action fields with quadratic reactants. -/
theorem common_of_returns (z : QuadraticTheory) (r : ReturnTheory)
    (N : Network) (hN : Admissible N) (hn : AtLeast 3 {C | PositiveCycle (massAction N) C}) :
    ∃ p, Equilibrium (massAction N) p ∧ ∀ C, PositiveCycle (massAction N) C → Inside C p :=
  common_equilibrium z jordan_slices r N hN hn

/-- The four-cycle threshold with no finiteness assumption. -/
theorem four_of_returns (z : QuadraticTheory) (r : ReturnTheory) :
    4 ≤ S₂ ↔ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p) :=
  four_threshold z jordan_slices r

end PositiveCycles
