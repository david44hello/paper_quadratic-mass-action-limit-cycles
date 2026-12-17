/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Cones
public import PositiveCycles.Origin.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The sign of the multiplier outside the small section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

theorem exterior_gap (z : Point) (hz : Exterior z) :
    0 < witness z * song.field.trace z - (1/2)*velocity z := by
  rw [gap_scaled]
  refine gap_pos ?_ (high_nonneg hz)
  have hr := hz.1
  unfold ρ R at hr
  unfold R
  ring_nf
  linarith only [hr]

/-- Every periodic trajectory in the origin nest missing the small section
has strictly positive logarithmic multiplier, for every positive period. -/
theorem exterior_multiplier {γ : ℝ → Point} {T : ℝ} (h : PeriodicSolution song.field γ T)
    (hn : range γ ∈ Nest song.field 0) (hm : ¬ HasHit (range γ)) :
    0 < logMultiplier song.field γ T :=
  multiplier_test (a := 1/2) (by norm_num) witness velocity witness_deriv
    witness_positive exterior_gap h hn hm

end Charts.Origin
end PositiveCycles
