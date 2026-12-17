/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Questions
public import PositiveCycles.ReturnTheorem

/-! # Distribution under the two full-plane bounds

These implications display the two full-plane bounds of Zegeling and,
for the last result, the Galias–Tucker count. The library proves those
facts separately. Direct and Threshold give unconditional proofs of
the distribution theorem and the corresponding implications.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

/-- Theorem A, including multiple cycles and entire vanishing faces. -/
theorem theorem_A (one : PlaneBound) (both : FourBound) (f : Field) (hf : Faces f) :
    OneEach f :=
  main_distribution one both return_theory f hf

/-- Corollary B. Once three distinct positive images occur, all positive
cycles surround one equilibrium. -/
theorem corollary_B (one : PlaneBound) (both : FourBound)
    (N : Network) (hN : Admissible N) (hn : AtLeast 3 {C | PositiveCycle (massAction N) C}) :
    ∃ p, Equilibrium (massAction N) p ∧ ∀ C, PositiveCycle (massAction N) C → Inside C p :=
  common_focus one both return_theory N hN hn

theorem threshold_B (one : PlaneBound) (both : FourBound) :
    4 ≤ S₂ ↔ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p) :=
  four_in_one one both return_theory

theorem three_of_negative (one : PlaneBound) (both : FourBound) (h : Charts.SonglingCount)
    (hn : ¬ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p)) : S₂ = 3 :=
  three_if_no_four one both return_theory h hn

end PositiveCycles
