/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Coefficient coordinates and the local flow along a periodic solution -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

abbrev Coords := (Fin 6 → ℝ) × (Fin 6 → ℝ)

def quadOfCoeffs (c : Fin 6 → ℝ) : Quad := ⟨c 0,c 1,c 2,c 3,c 4,c 5⟩

def ofCoeffs (c : Coords) : Field := ⟨quadOfCoeffs c.1,quadOfCoeffs c.2⟩

def flowMap (X : Field → Point → ℝ → Point) (z : Coords × Point × ℝ) :=
  X (ofCoeffs z.1) z.2.1 z.2.2

structure AnalyticFlowAt (f : Field) (γ : ℝ → Point) (T : ℝ)
    (X : Field → Point → ℝ → Point) : Prop where
  agrees : ∀ t ∈ Icc (0:ℝ) T, X f (γ 0) t = γ t
  solves : ∃ δ > (0:ℝ), ∀ᶠ q : Field × Point in 𝓝 (f,γ 0),
    X q.1 q.2 0 = q.2 ∧ ∀ t ∈ Ioo (-δ) (T+δ),
      HasDerivAt (X q.1 q.2) (q.1.eval (X q.1 q.2 t)) t
  analytic : ∀ t ∈ Icc (0:ℝ) T, ContDiffAt ℝ ω (flowMap X) (f.coeffs,γ 0,t)

end PositiveCycles
