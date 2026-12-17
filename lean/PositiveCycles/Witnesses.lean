/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far
public import PositiveCycles.Local
public import PositiveCycles.Small
import Mathlib.Tactic.NormNum

/-! # Three cycles around the origin and a fourth around the other equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts

/-- A lower count for the exact original field. The global upper count
is a separate assertion. -/
theorem song_witnesses :
    ∃ (C : Fin 3 → Orbit) (D : Orbit), Function.Injective C ∧
      (∀ i, C i ≠ D) ∧ (∀ i, C i ∈ Nest song.field 0) ∧ D ∈ Nest song.field (0,1) := by
  obtain ⟨C,hi,hc⟩ := song_small
  obtain ⟨D,hd,y,hy,hh⟩ := song_far
  have hk : 1/1000 < song.k ∧ song.k < 1/24 := by norm_num [song,Data.k]
  have hD := large_section song_family hd (hk.2.trans hy.1) hy.2 hh
  have hC (i : Fin 3) : C i ∈ Nest song.field 0 := by
    obtain ⟨h,x,hx,he⟩ := hc i
    exact small_section song_family h hx.1 (hx.2.trans hk.1) he
  refine ⟨C,D,hi,?_,hC,hD⟩
  intro i he
  have h₀ : C i ∈ Nest song.field (0,1) := he.symm ▸ hD
  have hn : (0:Point) ≠ (0,1) := fun h => (zero_ne_one : (0:ℝ) ≠ 1) (congrArg Prod.snd h)
  exact hn ((unique_focus (hC i).1.1).1.unique (hC i).2 h₀.2)

end Charts
end PositiveCycles
