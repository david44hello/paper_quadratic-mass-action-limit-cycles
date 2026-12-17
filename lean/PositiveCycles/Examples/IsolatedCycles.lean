/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Stationary
public import PositiveCycles.Examples.Bounds
public import PositiveCycles.Examples.EightCycles

/-! # Conditional consequences of a general trapping criterion

The examples in WholePlane and the bounds in DirectBounds have separate
proofs using a return after one turn.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter Topology

theorem eleven_cycles_of_trapping (zt : QuadraticTheory) (pb : BackwardTrapping) :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle baseField S ∧ PositiveCycle baseField T ∧
      Repelling baseField S ∧ Attracting baseField T ∧
      Surrounds baseField S p ∧ Surrounds baseField T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle baseField D → D = S ∨ D = T :=
  eleven_cycles zt pb multiplier_isolation

theorem eleven_network_cycles_of_trapping (zt : QuadraticTheory) (pb : BackwardTrapping) :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle (massAction eleven) S ∧ PositiveCycle (massAction eleven) T ∧
      Repelling (massAction eleven) S ∧ Attracting (massAction eleven) T ∧
      Surrounds (massAction eleven) S p ∧ Surrounds (massAction eleven) T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle (massAction eleven) D → D = S ∨ D = T :=
  eleven_network_cycles zt pb multiplier_isolation

theorem eight_cycles_of_trapping (zt : QuadraticTheory) (pb : BackwardTrapping) :
    ∃ k : ℝ, ExactEight k ∧ ∃ S T : Orbit, S ≠ T ∧
      PositiveCycle (massAction (eight k)) S ∧ PositiveCycle (massAction (eight k)) T ∧
      Repelling (massAction (eight k)) S ∧ Attracting (massAction (eight k)) T ∧
      chart k p ≠ chart k q ∧ Surrounds (massAction (eight k)) S (chart k p) ∧
      Surrounds (massAction (eight k)) T (chart k q) ∧
      ∀ D : Orbit, LimitCycle (massAction (eight k)) D → D = S ∨ D = T :=
  eight_cycles zt pb multiplier_isolation

theorem nearby_eight_of_trapping (zt : QuadraticTheory) (pb : BackwardTrapping)
    {k : ℝ} (hk : ExactEight k) :
    networkAt (ratesAt k) = eight k ∧
    ∀ᶠ r in 𝓝 (ratesAt k), Admissible (networkAt r) ∧ TwoNests (massAction (networkAt r)) :=
  nearby_eight zt pb multiplier_isolation hk

theorem rational_eight_of_trapping (zt : QuadraticTheory) (pb : BackwardTrapping)
    {k : ℝ} (hk : ExactEight k) :
    ratesAt k ∈ closure {r : Rates | (networkAt r).length = 8 ∧ DistinctSteps (networkAt r) ∧
      SmallProducts (networkAt r) ∧ Admissible (networkAt r) ∧ RationalRates (networkAt r) ∧
      TwoNests (massAction (networkAt r))} :=
  rational_eight zt pb multiplier_isolation hk

theorem rational_example_of_trapping (zt : QuadraticTheory) (pb : BackwardTrapping) :
    ∃ r : Rates, (networkAt r).length = 8 ∧ DistinctSteps (networkAt r) ∧
      SmallProducts (networkAt r) ∧ Admissible (networkAt r) ∧ RationalRates (networkAt r) ∧
      TwoNests (massAction (networkAt r)) :=
  rational_example zt pb multiplier_isolation

theorem cycle_upper_of_trapping (zt : QuadraticTheory) (pb : BackwardTrapping) :
    ∃ N : Network, N.length = 8 ∧ Admissible N ∧ SmallProducts N ∧ DistinctSteps N ∧
      RationalRates N ∧ SeparatedCycles (massAction N) :=
  cycle_upper zt pb multiplier_isolation

theorem reaction_bounds_of_trapping (zt : QuadraticTheory) (pb : BackwardTrapping) :
    sInf counts ∈ counts ∧ 5 ≤ sInf counts ∧ sInf counts ≤ 8 :=
  reaction_bounds zt pb multiplier_isolation

end PositiveCycles.Examples
