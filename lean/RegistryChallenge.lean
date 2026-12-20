-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Algebra.Ring.Periodic

/-!
# Uniqueness in two occupied positive nests of planar quadratic fields

Zero-top-level-definition, Mathlib-only standalone statement of **Theorem A** of
*Three or more positive limit cycles in a planar quadratic mass-action system
surround the same equilibrium*.

This statement module imports only three Mathlib modules, introduces zero
top-level custom definitions or interface structures (using explicit
theorem-local `let` bindings), and contains one intentional comparison
placeholder for Comparator verification. The companion proof module
(`RegistrySolution`) and proof library (`PositiveCycles`) discharge the theorem
with zero open proofs and only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

A real planar polynomial vector field `F = (P, Q)` of degree at most two is
given directly by its twelve real monomial coefficients
`(pc, px, py, pxx, pxy, pyy)` for `P` and `(qc, qx, qy, qxx, qxy, qyy)` for `Q`,
allowing lower-degree and degenerate fields:

- `evalQuad c x y xx xy yy z` evaluates
  `c + x * z.1 + y * z.2 + xx * z.1 ^ 2 + xy * z.1 * z.2 + yy * z.2 ^ 2`, and
  `fieldEval ... z = (P z, Q z)`.
- `faces` states the two weak inward axis inequalities on the nonnegative
  coordinate rays: `P(0, y) ≥ 0` for all `y ≥ 0` and `Q(x, 0) ≥ 0` for all
  `x ≥ 0`. Either component may vanish identically on its coordinate ray.
- `positive z` states `0 < z.1 ∧ 0 < z.2` (the open positive quadrant), and
  `equilibrium F z` states `F z = 0`.
- `periodicSolution F γ T` requires `0 < T`, `Function.Periodic γ T`,
  `∀ t : ℝ, HasDerivAt γ (F (γ t)) t` in the standard product topology and norm
  on `ℝ × ℝ`, and nonconstancy `∃ s t : ℝ, γ s ≠ γ t`.
- `periodicOrbit F C` identifies a periodic orbit with its image `Set.range γ`,
  counting each image once regardless of parametrization or multiple traversals.
- `limitCycle F C` requires `C` to be a periodic orbit isolated among periodic
  orbits inside some open neighborhood `U` of `C`, with no hyperbolicity or
  simplicity requirement; `positiveCycle F C` additionally requires every point
  of `C` to lie in the open positive quadrant.
- `inside C q` states `q ∉ C` and that `connectedComponentIn Cᶜ q` is bounded;
  `surrounds F C q` states `equilibrium F q ∧ inside C q`; and `positiveNest F q`
  is the set of positive limit cycles surrounding `q`.

The sole compared theorem `PlanarQuadraticCycles.two_occupied_positive_nests_unique`
states that under `faces`, for any two distinct points `p ≠ q`, if both
`positiveNest F p` and `positiveNest F q` are nonempty, then each contains a
unique positive limit cycle (`(∃! C, C ∈ positiveNest F p) ∧ (∃! C, C ∈ positiveNest F q)`),
retaining both directions of uniqueness with no prescription on the number or
simplicity of equilibria or hyperbolicity of cycles.

This comparison covers Theorem A alone. Corollary B, Proposition C and its
eleven- and eight-reaction network realizations, whole-plane finiteness or
integer-count statements (including the separate supporting count taking
Bamón's theorem as a hypothesis), and all other declarations in `PositiveCycles`
remain outside this comparison.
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
  sorry

end PlanarQuadraticCycles
