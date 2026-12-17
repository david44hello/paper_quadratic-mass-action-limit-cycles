/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.CountReduction
public import PositiveCycles.ReturnOrigin
public import PositiveCycles.Origin.Multiplier

/-! # The exact count for the original Songling field and its kinetic chart -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

theorem song_origin {C : Orbit} (hc : C ∈ Nest song.field 0) :
    ∃ x ∈ Ioo (0 : ℝ) (2/10^6), (x,0) ∈ C :=
  song_origin_of_multiplier (fun h hn hm => Origin.exterior_multiplier h hn hm) hc

theorem song_count : SonglingCount :=
  song_count_of_origin (fun _ hc => song_origin hc)

/-- The three cycles at the origin become exactly the positive cycles of
the network. The fourth cycle belongs to the other nest. -/
theorem songling_direct :
    ∃ N : Network, Admissible N ∧ Retains song (massAction N) ∧ ExactlyThree (massAction N) :=
  songling song_count

end Charts
end PositiveCycles
