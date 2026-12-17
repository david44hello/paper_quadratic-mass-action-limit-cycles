/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard
public import PositiveCycles.Four
public import PositiveCycles.OneBound

/-! # Distribution of positive limit cycles

The four-equilibrium bound follows from the comparison of Liénard arcs.
The simultaneous perturbation in the proof of Theorem A preserves enough
of both nests to apply that bound without a separate distribution input.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

/-- With four distinct finite real equilibria and two occupied nests,
each nest contains at most one limit cycle. -/
theorem four_bound : FourBound := four_bound_of_comparison Lienard.comparison

/-- Theorem A. No simplicity assumption on the equilibria or cycles. -/
theorem theorem_A_direct (f : Field) (hf : Faces f) : OneEach f :=
  theorem_A_of_four four_bound f hf

/-- Common enclosure under the face inequalities alone. -/
theorem single_focus_direct (f : Field) (hf : Faces f)
    (hn : AtLeast 3 {C | PositiveCycle f C}) :
    ∃ p, Equilibrium f p ∧ ∀ C, PositiveCycle f C → Inside C p :=
  single_focus four_bound f hf hn

/-- Corollary B for networks with at most two reactant molecules. -/
theorem corollary_B_direct (N : Network) (hN : Admissible N)
    (hn : AtLeast 3 {C | PositiveCycle (massAction N) C}) :
    ∃ p, Equilibrium (massAction N) p ∧ ∀ C, PositiveCycle (massAction N) C → Inside C p :=
  corollary_B_of_four four_bound N hN hn

/-- The four-cycle threshold in Corollary B. -/
theorem threshold_B_direct :
    4 ≤ S₂ ↔ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p) :=
  threshold_B_of_four four_bound

end PositiveCycles
