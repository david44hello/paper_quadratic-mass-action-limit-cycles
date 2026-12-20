-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Algebra.Ring.Periodic

import PositiveCycles.Direct

/-!
# Proof of the Standalone `PlanarQuadraticCycles` Comparison Theorem

Proves `PlanarQuadraticCycles.two_occupied_positive_nests_unique` with zero
top-level custom definitions, zero open proofs, and only Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) by privately importing
`PositiveCycles.Direct`.
-/

@[expose] public section

namespace PlanarQuadraticCycles

open Set

/-- Theorem A (two occupied positive nests): for any real planar polynomial
vector field `F = (P, Q)` of degree at most two satisfying the weak axis
inequalities `P(0, y) ≥ 0` (`y ≥ 0`) and `Q(x, 0) ≥ 0` (`x ≥ 0`), and any two
distinct points `p ≠ q`, if each has a nonempty nest of positive limit cycles
(isolated images of nonconstant periodic solutions lying wholly in `(0, ∞)²`
and enclosing that equilibrium in a bounded connected component of the
complement), then each such nest contains a unique positive limit cycle. -/
theorem two_occupied_positive_nests_unique :
    let evalQuad (c x y xx xy yy : ℝ) (z : ℝ × ℝ) : ℝ :=
      c + x * z.1 + y * z.2 + xx * z.1 ^ 2 + xy * z.1 * z.2 + yy * z.2 ^ 2
    let fieldEval (pc px py pxx pxy pyy qc qx qy qxx qxy qyy : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
      (evalQuad pc px py pxx pxy pyy z, evalQuad qc qx qy qxx qxy qyy z)
    let faces (pc px py pxx pxy pyy qc qx qy qxx qxy qyy : ℝ) : Prop :=
      (∀ y : ℝ, 0 ≤ y → 0 ≤ evalQuad pc px py pxx pxy pyy (0, y)) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ evalQuad qc qx qy qxx qxy qyy (x, 0))
    let positive (z : ℝ × ℝ) : Prop :=
      0 < z.1 ∧ 0 < z.2
    let equilibrium (F : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
      F z = 0
    let periodicSolution (F : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
      0 < T ∧ Function.Periodic γ T ∧ (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) ∧
        ∃ s t : ℝ, γ s ≠ γ t
    let periodicOrbit (F : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop :=
      ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), periodicSolution F γ T ∧ range γ = C
    let limitCycle (F : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop :=
      periodicOrbit F C ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ C ⊆ U ∧
        ∀ D : Set (ℝ × ℝ), periodicOrbit F D → D ⊆ U → D = C
    let positiveCycle (F : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop :=
      limitCycle F C ∧ ∀ z ∈ C, positive z
    let inside (C : Set (ℝ × ℝ)) (q : ℝ × ℝ) : Prop :=
      q ∉ C ∧ ∃ R : ℝ, ∀ z ∈ connectedComponentIn Cᶜ q, ‖z‖ ≤ R
    let surrounds (F : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) (q : ℝ × ℝ) : Prop :=
      equilibrium F q ∧ inside C q
    let positiveNest (F : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : Set (Set (ℝ × ℝ)) :=
      {C | positiveCycle F C ∧ surrounds F C q}
    ∀ (pc px py pxx pxy pyy qc qx qy qxx qxy qyy : ℝ),
      faces pc px py pxx pxy pyy qc qx qy qxx qxy qyy →
      let F := fieldEval pc px py pxx pxy pyy qc qx qy qxx qxy qyy
      ∀ p q : ℝ × ℝ, p ≠ q →
        (positiveNest F p).Nonempty → (positiveNest F q).Nonempty →
        (∃! C, C ∈ positiveNest F p) ∧ (∃! C, C ∈ positiveNest F q) := by
  intro evalQuad fieldEval faces positive equilibrium periodicSolution periodicOrbit
    limitCycle positiveCycle inside surrounds positiveNest
    pc px py pxx pxy pyy qc qx qy qxx qxy qyy hfaces F
  exact PositiveCycles.theorem_A_direct
    ⟨⟨pc, px, py, pxx, pxy, pyy⟩, ⟨qc, qx, qy, qxx, qxy, qyy⟩⟩ hfaces

end PlanarQuadraticCycles
