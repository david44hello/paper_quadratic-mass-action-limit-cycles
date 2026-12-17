/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.EastUpper
public import PositiveCycles.Origin.EastLower
public import PositiveCycles.Origin.WestUpper
public import PositiveCycles.Origin.WestLower
import Mathlib.Tactic.Linarith

/-! # Nonnegativity of the homogeneous part throughout the exterior region -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

theorem high_nonneg {z : Point} (hz : Exterior z) : 0 ≤ high (25*z.1) (25*z.2) 1 := by
  apply cover east_upper west_upper east_lower west_lower
  · linarith only [hz.2.1]
  · linarith only [hz.2.2]

end Charts.Origin
end PositiveCycles
