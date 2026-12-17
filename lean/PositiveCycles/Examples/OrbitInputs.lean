/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Certificates
public import PositiveCycles.Inputs
public import PositiveCycles.Dynamics

/-! # Two sufficient conditions for the trapping argument

The explicit examples also have direct proofs. The one-turn construction
avoids a general trapping principle, and `multiplier_isolation` proves
the second condition below.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter Topology

/-- Trapping-region form of the planar Poincaré–Bendixson theorem.
At a boundary point every curve tangent to the backward field enters
the interior for small positive time. -/
def BackwardTrapping : Prop :=
  ∀ (F : Field) (K : Set Point), IsCompact K → K.Nonempty →
    (∀ z ∈ K, ¬ Equilibrium F z) →
    (∀ z ∈ frontier K, ∀ γ : ℝ → Point, γ 0 = z → HasDerivAt γ (-F.eval z) 0 →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ interior K) →
    ∃ S : Orbit, PeriodicOrbit F S ∧ S ⊆ K

/-- A periodic orbit with nonzero divergence integral is isolated. -/
def MultiplierIsolation : Prop :=
  ∀ (F : Field) (γ : ℝ → Point) (T : ℝ), PeriodicSolution F γ T →
    logMultiplier F γ T ≠ 0 → LimitCycle F (range γ)


end PositiveCycles.Examples
