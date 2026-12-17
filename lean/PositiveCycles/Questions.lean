/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Main
public import PositiveCycles.Songling
public import PositiveCycles.Examples.DirectBounds
import Mathlib.Tactic.NormNum

/-! # Consequences of the two open questions

These statements give the alternatives. They do not choose between them.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

theorem three_if_no_four (one : PlaneBound) (both : FourBound) (r : ReturnTheory)
    (h : Charts.SonglingCount)
    (hn : ¬ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p)) : S₂ = 3 := by
  refine le_antisymm ?_ (Charts.lower_bound h)
  have h₄ : ¬ (4:ℕ∞) ≤ S₂ := mt (four_in_one one both r).mp hn
  have hle : S₂ ≤ (↑(3:ℕ) : ℕ∞) := by
    refine iSup_le fun n => iSup_le fun hw => Nat.cast_le.mpr ?_
    by_contra! hgt
    obtain ⟨N,hN,hc⟩ := hw
    have h' := (threshold_iff 3).mpr ⟨N,hN,hc.restrict hgt⟩
    exact h₄ (by norm_num at h'; exact h')
  norm_num at hle
  exact hle

theorem reaction_alternatives :
    sInf counts = 5 ∨ sInf counts = 6 ∨ sInf counts = 7 ∨ sInf counts = 8 := by
  obtain ⟨_, h₁, h₂⟩ := reaction_bounds_direct
  omega

end PositiveCycles
