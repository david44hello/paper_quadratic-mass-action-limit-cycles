/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.Compact

/-! # Existence and isolation of the cycle about the second Songling focus

The lowest periodic point on the downward ray in the trapping region
lies strictly above the tilted boundary. Nonisolation would provide
periodic points on the same section below it.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

theorem Far.Trap.above (h : Far.Trap) {y : ℝ} (hy : y ∈ h.hits) : 1/24 < y := by
  obtain ⟨hi,D,hD,hh⟩ := hy
  have hs := h.trapped hi hD hh
  obtain ⟨γ,h₀,hr,hd⟩ := hD.rebase hh
  have hg := hd 0
  rw [Far.field,h₀] at hg
  have hm := (vel_snd hg).sub (((vel_fst hg).div_const 30).const_add (1/24))
  refine hi.1.lt_of_ne ?_
  intro he
  have hn : 0 < Far.Q 0 y - Far.P 0 y / 30 := by simpa [he] using Far.tilt 0
  have hu := Slices.up_of_pos hm (by simp [h₀,he]) hn
  obtain ⟨s,hs'⟩ := hu.1.exists
  have hc := (hs (show γ s ∈ D by rw [← hr]; exact mem_range_self _)).2.1
  exact (sub_neg.mp hs').not_ge hc

theorem song_far : ∃ D : Orbit, LimitCycle song.field D ∧
    ∃ y ∈ Ioo (1/24 : ℝ) 1, (0,y) ∈ D := by
  obtain ⟨h⟩ := Far.trapping
  obtain ⟨D,hD,_,y,hy,hh⟩ := h.periodic
  obtain ⟨m,hm,hmin⟩ := h.compact_hits.exists_isLeast ⟨y,hy,D,hD,hh⟩
  have hlow := h.above hm
  obtain ⟨hi,A,hA,hx⟩ := hm
  refine ⟨A,?_,m,⟨hlow,hi.2.trans_lt h.interval.2⟩,hx⟩
  by_contra hn
  have hc : Continuous (fun t : ℝ => ((0,t) : Point)) := by fun_prop
  have hp := (hc.tendsto m).eventually (Far.open_orbit hA hn hx)
  obtain ⟨t,⟨ht,ht'⟩,hlt⟩ := (((hp.and (eventually_gt_nhds hlow)).filter_mono
    (nhdsWithin_le_nhds (s := Iio m))).and self_mem_nhdsWithin).exists
  change t < m at hlt
  exact hlt.not_ge (hmin ⟨⟨ht'.le,hlt.le.trans hi.2⟩,ht⟩)

end Charts
end PositiveCycles
