/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Cover
public import PositiveCycles.Outer.Sector1A
public import PositiveCycles.Outer.Sector1B
public import PositiveCycles.Outer.Sector2
public import PositiveCycles.Outer.Sector3
public import PositiveCycles.Outer.Sector4
public import PositiveCycles.Outer.Sector5

/-! # The cycle at the second Songling equilibrium is unique

The quartic test uses the exact parameters of the field. Each of the
five initial cones is subdivided by adding pairs of its generating
rays. On each resulting cone, expansion of the homogeneous polynomial
gives the strict sign for nonnegative coordinates away from the focus.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts

theorem Outer.test_positive (p : Point) (hp : Outer.area p) :
    0 < Outer.gap (5*p.1) (p.2-1) 1 :=
  Outer.cover (Outer.ac Outer.sector1A Outer.sector1B) Outer.sector2
    Outer.sector3 Outer.sector4 Outer.sector5 p hp

theorem song_far_unique : (Nest song.field (0,1)).Subsingleton :=
  Outer.unique (Outer.H_cert Outer.test_positive)

end Charts
end PositiveCycles
