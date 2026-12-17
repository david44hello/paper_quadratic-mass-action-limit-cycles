/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ExactCount

/-! # The fourth orbit in the rational kinetic chart

The origin nest becomes exactly the positive cycles. The remaining
periodic image is still a limit cycle in the plane.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Charts

theorem song_distribution :
    ∃ (C : Fin 3 → Orbit) (D : Orbit), Function.Injective C ∧
      (∀ i, C i ≠ D) ∧ (∀ i, C i ∈ Nest song.field 0) ∧ D ∈ Nest song.field (0,1) ∧
      ∀ E, LimitCycle song.field E → E = D ∨ ∃ i, E = C i :=
  song_allocation song_count

theorem kinetic_loss :
    Examples.Kinetic (kineticField song) ∧
    ∃ D ∈ Nest song.field (0,1), LimitCycle (kineticField song) (chart song '' D) ∧
      ∃ z ∈ chart song '' D, ¬ Positive z := by
  obtain ⟨_,D,_,_,_,hd,_⟩ := song_distribution
  have h := cycle_chart song_family hd.1
  refine ⟨chart_kinetic song_family,D,hd,h,?_⟩
  by_contra! hn
  exact second_excluded song_family hd ⟨h,hn⟩

theorem exact_chart : Retains song (kineticField song) ∧ ExactlyThree (kineticField song) :=
  ⟨explicit_retains song_family,chart_exactly_three song_count⟩

end Coverage
end PositiveCycles
