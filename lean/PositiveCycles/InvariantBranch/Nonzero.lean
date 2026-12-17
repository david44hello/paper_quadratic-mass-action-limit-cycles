/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Straight
public import PositiveCycles.InvariantBranch.Reciprocal

/-! # Uniqueness in a nest whose trace is nonzero -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

variable {f : Field} {a : ℝ}

theorem nonzero (hn : Normal f) (hd : damping f a ≠ 0) : (Nest f (a,0)).Subsingleton := by
  intro C hC D hD
  have ha : a ≠ 0 := (axis hn hC).1
  obtain ⟨t,ht,hp,he,hor⟩ := position hn hC hd
  obtain ⟨d⟩ : Nonempty (Chart f a) := by
    rcases hor with h|h
    · exact straight hn ha hC.2.1 he hp h.1 h.2
    · exact reciprocal hn ha hC.2.1 he hp (right_ne_zero_of_mul ht.ne') h.1 h.2
  exact d.unique hn hC hD

end InvariantBranch
end PositiveCycles
