/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReactionMinimum.Reduce
public import PositiveCycles.Examples.DirectBounds
import Mathlib.Order.Lattice.Nat

/-! # Equality of the minimum with and without repetitions and self reactions -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ReactionMinimum

open Examples

def unrestricted : Set ℕ :=
  {n | ∃ N : Network, N.length = n ∧ Admissible N ∧
    SmallProducts N ∧ SeparatedCycles (massAction N)}

theorem unrestricted_of {n : ℕ} (hn : n ∈ counts) : n ∈ unrestricted := by
  obtain ⟨N,hN,ha,hb,_,hc⟩ := hn
  exact ⟨N,hN,ha,hb,hc⟩

theorem identical : sInf unrestricted = sInf counts := by
  have hn := unrestricted_of reaction_bounds_direct.1
  refine le_antisymm (Nat.sInf_le hn) ?_
  obtain ⟨N,hN,ha,hb,hc⟩ :=
    Nat.sInf_mem (show unrestricted.Nonempty from ⟨_,hn⟩)
  obtain ⟨M,hl,hu,hv,hd,he⟩ := reduce N ha hb
  have hm : M.length ∈ counts := ⟨M,rfl,hu,hv,hd,by rwa [he]⟩
  exact (Nat.sInf_le hm).trans (hl.trans_eq hN)

end ReactionMinimum
end PositiveCycles
