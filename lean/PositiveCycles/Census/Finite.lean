/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Single
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic

/-! # Finiteness of the population without counting any labelled duplicates -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

theorem finite : Population.Finite := by
  let project := fun f : Site → Fin 4 × Fin 4 => fun i : Site => ((f i).1.val,(f i).2.val)
  refine Set.Finite.image Class ((Set.finite_range project).subset ?_)
  intro d hd
  have h : Valid d := hd.1
  have hx (i) : (d i).1 < 4 := by have := h.2 i; omega
  have hy (i) : (d i).2 < 4 := by have := h.2 i; omega
  exact ⟨fun i => (⟨_,hx i⟩,⟨_,hy i⟩),rfl⟩

end Census
end PositiveCycles
