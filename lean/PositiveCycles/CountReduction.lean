/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer
public import PositiveCycles.Witnesses
import Mathlib.Tactic.NormNum

/-! # Reducing exhaustion on the plane to the small section at the origin -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

theorem song_count_of_origin
    (h : ∀ C ∈ Nest song.field 0, ∃ x ∈ Ioo (0 : ℝ) (2/10^6), (x,0) ∈ C) :
    SonglingCount := by
  obtain ⟨C,hi,hc,hall⟩ := song_local
  obtain ⟨D,hd,y,hy,hh⟩ := song_far
  have hk : 1/1000 < song.k ∧ song.k < 1/24 := by norm_num [song,Data.k]
  have hD := large_section song_family hd (hk.2.trans hy.1) hy.2 hh
  have hC (i : Fin 3) : C i ∈ Nest song.field 0 := by
    obtain ⟨x,hx,he⟩ := (hc i).2.1
    exact small_section song_family (hc i).1 hx.1 (hx.2.trans hk.1) he
  refine ⟨C,D,hi,?_,fun i => ⟨(hc i).1,(hc i).2.1⟩,⟨hd,y,hy,hh⟩,?_⟩
  · intro i he
    have h₀ : C i ∈ Nest song.field (0,1) := he.symm ▸ hD
    have hn : (0:Point) ≠ (0,1) := fun h' => (zero_ne_one : (0:ℝ) ≠ 1) (congrArg Prod.snd h')
    exact hn ((unique_focus (hC i).1.1).1.unique (hC i).2 h₀.2)
  intro E hE
  obtain ⟨p,hp⟩ := enclosed hE.1
  rcases ((classical_roots song song_family).2.2.2 p).mp hp.1 with rfl|rfl
  · exact Or.inr (hall _ hE (h _ ⟨hE,hp⟩))
  · exact Or.inl (song_far_unique ⟨hE,hp⟩ hD)

end Charts
end PositiveCycles
