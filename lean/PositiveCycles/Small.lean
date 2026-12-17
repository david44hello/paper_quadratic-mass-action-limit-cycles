/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Three
public import PositiveCycles.Songling
import Mathlib.Tactic.NormNum

/-! # Three small cycles in the Songling field and the network lower bound -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts

/-- Three isolated images of the exact Songling field at the origin,
each meeting the indicated short positive vertical section. -/
theorem song_small :
    ∃ C : Fin 3 → Orbit, Function.Injective C ∧
      ∀ i, LimitCycle song.field (C i) ∧ ∃ y ∈ Ioo (0:ℝ) (1/1000), (0,y) ∈ C i := by
  obtain ⟨v,hinj,hv⟩ := Small.zeros
  choose C hc hh using fun i => Small.realize (hv i).1 (hv i).2
  refine ⟨C,?_,fun i => ⟨hc i,Small.vertical_hit (hv i).1 (hc i).1
    ((hh i _ (hv i).1).mpr rfl)⟩⟩
  intro i j he
  have hx := (hh i _ (hv i).1).mpr rfl
  rw [he] at hx
  exact hinj ((hh j _ (hv i).1).mp hx)

/-- The three cycles transfer to a single positive nest without
using an upper count for the Songling system. -/
theorem song_lower : 3 ≤ S₂ := by
  obtain ⟨C,hi,hc⟩ := song_small
  have hk : 1/1000 < song.k := by norm_num [Data.k,song]
  have hn : AtLeast 3 (Nest song.field 0) := by
    refine ⟨C,hi,?_⟩
    intro i
    obtain ⟨h,y,hy,he⟩ := hc i
    exact small_section song_family h hy.1 (hy.2.trans hk) he
  obtain ⟨N,hN,_,hv⟩ := three_retained song_family hn
  have h := (threshold_iff 2).mpr ⟨N,hN,hv.mono fun _ he => he.1⟩
  norm_num at h
  exact h

end Charts
end PositiveCycles
