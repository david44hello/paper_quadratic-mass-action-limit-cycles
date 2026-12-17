/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Real.Sqrt

/-! # Half-squared speeds on the two parts of an arc -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

def half (u : ℝ → ℝ) (t : ℝ) := u t ^ 2 / 2

/-- At a common turn both speeds vanish. The half-squares are
differentiable in the interior up to, but excluding, that turn. -/
structure Arc (k : ℝ → ℝ) (T m : ℝ) (u v : ℝ → ℝ) : Prop where
  length : T < m
  cu : ContinuousOn u (Icc T m)
  cv : ContinuousOn v (Icc T m)
  pu : ∀ t ∈ Ico T m, 0 < u t
  pv : ∀ t ∈ Ico T m, 0 < v t
  zu : u m = 0
  zv : v m = 0
  du : ∀ t ∈ Ioo T m, HasDerivAt (half u) (u t - k t) t
  dv : ∀ t ∈ Ioo T m, HasDerivAt (half v) (-v t - k t) t

def Positive (k : ℝ → ℝ) (T m : ℝ) :=
  ContinuousOn k (Icc T m) ∧ ∀ t ∈ Icc T m, 0 < k t

end Turns
end PositiveCycles
