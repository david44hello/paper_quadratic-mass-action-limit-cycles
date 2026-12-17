/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Windows

/-! # The affine normal form for the two-nest problem

We retain the unscaled negative coefficient of x² in the second equation.
Compare the Cherkas form in A. Zegeling, Nests of limit cycles in quadratic
systems (2024), §4.1. -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

/-- The first equation is x′ = 1 + xy. There is one equilibrium
on either side of the contact-free line x = 0. -/
structure Canonical (f : Field) (p q : Point) : Prop where
  first : f.P = ⟨1,0,0,0,1,0⟩
  leading : f.Q.xx < 0
  power : f.Q.yy ∈ Ioo (0:ℝ) 1
  left : Equilibrium f p
  right : Equilibrium f q
  ordered : p.1 < 0 ∧ 0 < q.1
  only : ∀ z, Equilibrium f z → z = p ∨ z = q

def CanonicalExclusion : Prop :=
  ∀ (f : Field) (p q : Point), Canonical f p q →
    PairPersists f p → PairPersists f q → False

end Plane
end PositiveCycles
