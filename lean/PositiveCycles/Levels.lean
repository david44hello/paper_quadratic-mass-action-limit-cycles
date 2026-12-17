/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Levels.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A half-line for the analytic comparison -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Levels

open Cherkas Balance

variable {f : Field} {p q : Point} {a c x y : ℝ}

/-- When both sides realize both strict signs at every level, one
of the two foci has the endpoint inequalities and strict ordering. -/
theorem select (hf : Regular f p q) (hs : OccupiedSides f) :
    ∃ a : ℝ, (a = p.1 ∨ a = q.1) ∧ Selected f a := by
  obtain ⟨a,ha,ho⟩ := choose_ray hf hs
  have d : Choice f p q a := ⟨hf,hs,ha,ho⟩
  exact ⟨a,ha,(endpoint_pos hf).1,(endpoint_pos hf).2,span_ne hf hs,
    d.focus,d.inner,d.outer,d.match_level,d.order⟩

end Levels
end PositiveCycles
