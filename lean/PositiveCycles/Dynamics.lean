/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Hyperbolic orbits in a planar autonomous field -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

/-- In the plane the nontrivial Floquet multiplier is the exponential of
this integral. We specify its sign relative to one by its logarithm. -/
def logMultiplier (f : Field) (γ : ℝ → Point) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, f.trace (γ t)

def Repelling (f : Field) (C : Orbit) : Prop :=
  LimitCycle f C ∧ ∃ γ T, PeriodicSolution f γ T ∧ range γ = C ∧ 0 < logMultiplier f γ T

def Attracting (f : Field) (C : Orbit) : Prop :=
  LimitCycle f C ∧ ∃ γ T, PeriodicSolution f γ T ∧ range γ = C ∧ logMultiplier f γ T < 0

def Hyperbolic (f : Field) (C : Orbit) : Prop := Repelling f C ∨ Attracting f C

end PositiveCycles
