/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Normal
public import PositiveCycles.Cherkas
public import PositiveCycles.Comparison

/-! # Distribution for unrestricted planar quadratic vector fields

The two-nest distribution property of A. Zegeling, Nests of limit cycles
in quadratic systems (2024), Theorem 1.2, in the formulation of PlaneBound.
This proof treats perturbations preserving pairs at both foci and uses
the four-real bound proved separately in PositiveCycles.Direct. -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

/-- Of any two distinct nests in the plane, at least one has at most
one isolated periodic image. No face inequalities are imposed. -/
theorem plane_bound : PlaneBound :=
  Plane.of_canonical (Cherkas.comparison_suffices Comparison.comparison)

end PositiveCycles
