/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Targets

/-! # Distribution statements for unrestricted planar fields -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

/-- The conclusion of A. Zegeling, Nests of limit cycles in quadratic systems
(2024), Theorem 1.2, proved here in `plane_bound`. A nest may be empty. -/
def PlaneBound : Prop :=
  ∀ (f : Field) (p q : Point), p ≠ q →
    (Nest f p).Subsingleton ∨ (Nest f q).Subsingleton

/-- The four-real-equilibrium case of Theorem 5.4 of the same paper,
proved here in `four_bound`. Both nests are occupied. -/
def FourBound : Prop :=
  ∀ (f : Field) (p q : Point), FourReal f → p ≠ q → Occupied f p → Occupied f q →
    (Nest f p).Subsingleton

end PositiveCycles
