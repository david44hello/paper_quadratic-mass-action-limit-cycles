/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Arc
import Mathlib.Tactic.Linarith

/-! # The chosen flow solves the equation between two reachable times -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

variable {G : Field} {x : Point} {a b : ℝ}

theorem derivative_on (h : ExistsAt G x b) {t : ℝ} (ht : t ∈ uIcc 0 b) :
    HasDerivWithinAt (flow G x) (G.eval (flow G x t)) (uIcc 0 b) t := by
  obtain ⟨γ,hγ⟩ := h
  rw [hγ.agree ht]
  exact (hγ.2 t ht).hasDerivWithinAt.congr_of_mem (fun _ hs => hγ.agree hs) ht

theorem solves_between (ha : a < 0) (hb : 0 < b)
    (h₁ : ExistsAt G x a) (h₂ : ExistsAt G x b) (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (flow G x) (G.eval (flow G x t)) t := by
  have hl := @derivative_on G x a h₁
  have hr := @derivative_on G x b h₂
  rw [uIcc_of_ge ha.le] at hl
  rw [uIcc_of_le hb.le] at hr
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact (@hl t ⟨ht.1.le,h.le⟩).hasDerivAt (Icc_mem_nhds ht.1 h)
  · have h := (@hl 0 (right_mem_Icc.mpr ha.le)).union (@hr 0 (left_mem_Icc.mpr hb.le))
    rw [Icc_union_Icc_eq_Icc ha.le hb.le] at h
    exact h.hasDerivAt (Icc_mem_nhds ha hb)
  · exact (@hr t ⟨h.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds h ht.2)

end LocalFlow
end PositiveCycles
