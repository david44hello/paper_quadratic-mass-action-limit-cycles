/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Allocation
public import PositiveCycles.Retention
public import PositiveCycles.Corollary
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-! # Three positive cycles from the Songling section data -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

theorem song_family : Family song := Or.inl rfl

/-- The separation of the two nests follows from the reported section
coordinates, without an additional hypothesis on the nesting. -/
theorem song_allocation (h : SonglingCount) :
    ∃ (C : Fin 3 → Orbit) (D : Orbit), Function.Injective C ∧
      (∀ i, C i ≠ D) ∧ (∀ i, C i ∈ Nest song.field 0) ∧ D ∈ Nest song.field (0,1) ∧
      ∀ E, LimitCycle song.field E → E = D ∨ ∃ i, E = C i := by
  obtain ⟨C, D, hi, hd, hC, ⟨hD, y, hy, hh⟩, hall⟩ := h
  have hk : 1/1000 < song.k ∧ song.k < 1/24 := by norm_num [Data.k, song]
  refine ⟨C, D, hi, hd, ?_, large_section song_family hD (hk.2.trans hy.1) hy.2 hh, hall⟩
  intro i
  obtain ⟨hc, u, hu, ht⟩ := hC i
  exact small_section song_family hc hu.1 (hu.2.trans hk.1) ht

theorem chart_exactly_three (h : SonglingCount) : ExactlyThree (kineticField song) := by
  obtain ⟨C, D, hi, _, hC, hD, hall⟩ := song_allocation h
  refine ⟨⟨fun i => chart song '' C i, (chart_image_injective song).comp hi,
    fun i => (first_retained song_family (hC i)).1⟩, ?_⟩
  rintro ⟨F, hf, hp⟩
  have he (i) : ∃ j, F i = chart song '' C j := by
    obtain ⟨E, hE, he⟩ := cycle_back song_family (hp i).1
    rcases hall _ hE with rfl | ⟨j, rfl⟩
    · exact (second_excluded song_family hD (he ▸ (hp i : PositiveCycle _ _))).elim
    · exact ⟨j, he⟩
  choose index heq using he
  have hin : Function.Injective index := by
    intro i j hij
    apply hf
    rw [heq i, heq j, hij]
  have hle := Fintype.card_le_of_injective index hin
  simp at hle

/-- The kinetic network and its positive count follow from the original
four-cycle count and section enclosures, proved in `song_count`. -/
theorem songling (h : SonglingCount) :
    ∃ N : Network, Admissible N ∧ Retains song (massAction N) ∧
      ExactlyThree (massAction N) := by
  obtain ⟨N, hN, he⟩ := (kinetic_iff _).mp (chart_kinetic song_family)
  refine ⟨N, hN, ?_⟩
  rw [he]
  exact ⟨explicit_retains song_family, chart_exactly_three h⟩

theorem lower_bound (h : SonglingCount) : 3 ≤ S₂ := by
  obtain ⟨N, hN, _, h₃, _⟩ := songling h
  have he := (threshold_iff 2).mpr ⟨N, hN, h₃⟩
  norm_num at he
  exact he

end Charts
end PositiveCycles
