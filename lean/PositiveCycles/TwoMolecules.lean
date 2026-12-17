/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TwoMolecules.Negative
public import PositiveCycles.TwoMolecules.Coefficients

/-! # Exclusion for networks having at most two molecules on either side

Negative divergence for a smooth weight rules out a periodic image.
If all the terms giving the strict sign vanish, a first integral
precludes isolation instead.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Examples
open TwoMolecules

theorem no_bimolecular_cycle (N : Network) (hN : Admissible N)
    (hp : ∀ a ∈ N, a.k + a.l ≤ 2) (C : Orbit) :
    ¬ PositiveCycle (massAction N) C := by
  intro hc
  obtain ⟨ha,hb⟩ := TwoMolecules.pure hN hp
  by_cases hf : Flat (massAction N)
  · exact conservative_case hf hc
  apply strict_case hc.1.1 hc.2
  intro z hz
  exact lt_of_not_ge fun hn => hf (flat_of_nonneg (kinetic_massAction hN) ha hb hz hn)

end Examples
end PositiveCycles
