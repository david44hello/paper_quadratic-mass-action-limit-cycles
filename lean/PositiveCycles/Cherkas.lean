/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Damping
public import PositiveCycles.Cherkas.Changes
public import PositiveCycles.Cherkas.Perturb

/-! # Reduction of two persistent nests to the Liénard comparison -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

/-- Only the comparison of the Liénard circuits remains in this implication.
No isolation property is assumed for the two pairs of transformed circuits. -/
theorem comparison_suffices (ex : Comparison) : Plane.CanonicalExclusion := by
  intro f p q h hp hq
  obtain ⟨g,hg,hl,hr,hp',hq'⟩ := remove_zero h hp hq
  have h₁ := two_of_pair hg hg.left hl
  have h₂ := two_of_pair hg hg.right hr
  exact ex g p q ⟨hg,positive_mixed hg h₁ h₂,hp',hq'⟩ h₁ h₂

end Cherkas
end PositiveCycles
