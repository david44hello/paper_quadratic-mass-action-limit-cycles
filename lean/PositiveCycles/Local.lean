/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local.Roots
public import PositiveCycles.Local.Minimum

/-! # The exact local count for Songling on the small horizontal section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts

open PositiveCycles.Charts.Small

/-- Every limit cycle with a positive horizontal hit below the cutoff
is one of the three indicated images. The exhaustion is local. -/
theorem song_local :
    ∃ C : Fin 3 → Orbit, Function.Injective C ∧
      (∀ i, LimitCycle song.field (C i) ∧
        (∃ y ∈ Ioo (0:ℝ) (1/1000), (0,y) ∈ C i) ∧
        ∃ x ∈ Ioo (0:ℝ) (2/10^6), (x,0) ∈ C i) ∧
      ∀ D, LimitCycle song.field D →
        (∃ x ∈ Ioo (0:ℝ) (2/10^6), (x,0) ∈ D) → ∃ i, D = C i := by
  obtain ⟨v,hi,hv⟩ := Small.zeros
  choose C hc hh using fun i => Small.realize (hv i).1 (hv i).2
  have he (i) := (hh i _ (hv i).1).mpr rfl
  refine ⟨C,?_,fun i => ⟨hc i,vertical_hit (hv i).1 (hc i).1 (he i),v i,(hv i).1,he i⟩,?_⟩
  · intro i j hij
    have hx := he i
    rw [hij] at hx
    exact hi ((hh j _ (hv i).1).mp hx)
  rintro D hd ⟨x,hx,hxd⟩
  obtain ⟨i,rfl⟩ := Local.exhaustive hi hv hx (Local.fixed_of_mem hd.1 hx hxd)
  refine ⟨i,?_⟩
  by_contra hne
  exact disjoint_left.mp (hd.1.disjoint (hc i).1 hne) hxd (he i)

end Charts
end PositiveCycles
