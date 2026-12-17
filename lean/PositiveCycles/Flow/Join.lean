/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Arc
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! # Concatenation and uniqueness of forward arcs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

variable {G : Field} {x : Point} {s t : ℝ}

theorem connect (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : ExistsAt G x s) (k : ExistsAt G (flow G x s) t) :
    ExistsAt G x (s+t) ∧ flow G x (s+t) = flow G (flow G x s) t := by
  obtain ⟨γ,hγ⟩ := h
  obtain ⟨η,hη⟩ := k
  rw [hγ.value] at hη
  obtain ⟨α,hα⟩ := Examples.Turn.glue hs ht ((Arc.positive hs).mp hγ) ((Arc.positive ht).mp hη)
  have ha := (Arc.positive (add_nonneg hs ht)).mpr hα
  have hx : flow G x s = α s :=
    ha.agree (show s ∈ uIcc 0 (s+t) by rw [uIcc_of_le (add_nonneg hs ht)]; exact ⟨hs,by linarith⟩)
  have hh : Arc G (flow G x s) t (fun u => α (s+u)) := by
    apply (Arc.positive ht).mpr
    refine ⟨by simpa using hx.symm,?_⟩
    intro u hu
    exact (hα.2 (s+u) ⟨add_nonneg hs hu.1,add_le_add_right hu.2 s⟩).comp_const_add s u
  exact ⟨⟨_,ha⟩,ha.value.trans hh.value.symm⟩

end LocalFlow
end PositiveCycles
