/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Direct
public import PositiveCycles.Small
import Mathlib.Tactic.NormNum

/-! # Implication of a negative answer to the four-cycle question -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

/-- The premise is the negative answer to the first open question.
The proof uses neither a global count for the Songling system nor
a bound on the size of a nest in an unrestricted quadratic system. -/
theorem three_of_negative_direct
    (hn : ¬ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p)) : S₂ = 3 := by
  refine le_antisymm ?_ Charts.song_lower
  have h₄ : ¬ (4:ℕ∞) ≤ S₂ := mt threshold_B_direct.mp hn
  have hle : S₂ ≤ (↑(3:ℕ) : ℕ∞) := by
    refine iSup_le fun n => iSup_le fun hw => Nat.cast_le.mpr ?_
    by_contra! hgt
    obtain ⟨N,hN,hc⟩ := hw
    have h' := (threshold_iff 3).mpr ⟨N,hN,hc.restrict hgt⟩
    exact h₄ (by norm_num at h'; exact h')
  norm_num at hle
  exact hle

end PositiveCycles
