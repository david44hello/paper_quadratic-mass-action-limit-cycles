/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Displacements
public import PositiveCycles.IsolatedImage
public import PositiveCycles.Examples.Repeat
import Mathlib.Tactic.Linarith

/-! # An isolated return zero gives an isolated periodic image with a unique section hit -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Examples.Turn

variable {s t : ℝ} {C : Orbit}

def SingleHit (C : Orbit) (s : ℝ) := ∀ t ∈ starts, (t,0) ∈ C ↔ t = s

theorem periodic_at (hs : s ∈ starts) (he : ret s = s) :
    ∃ C, PeriodicOrbit song.field C ∧ SingleHit C s := by
  obtain ⟨γ,h⟩ := segment hs
  have ht := (hit hs).1
  have hh : Segment song.field.eval (s,0) (time s) γ :=
    ⟨h.1,fun _ hu => h.2 _ (Icc_subset_Icc_right ht.2.le hu)⟩
  have hend : γ (time s) = (s,0) := by
    rw [← follows h (Ioo_subset_Icc_self ht),endpoint hs,he]
  have hn : song.field.eval (s,0) ≠ 0 := fun e => (axis_regular hs.1).ne' (congrArg Prod.snd e)
  obtain ⟨η,hη,h₀,hsub⟩ := repeat_segment ht.1 hh hend hn
  refine ⟨_,⟨η,_,hη,rfl⟩,?_⟩
  intro r hr
  constructor
  · intro hm
    obtain ⟨u,hu,hu'⟩ := hsub hm
    rcases hu.1.eq_or_lt with eq|hlt
    · rw [← eq,h.1] at hu'
      exact (congrArg Prod.fst hu').symm
    have hu8 := hu.2.trans_lt ht.2
    have hi : Hit s u := by
      rw [Hit,follows h ⟨hlt.le,hu8.le⟩,hu']
      exact ⟨⟨hlt,hu8⟩,hr.1,rfl⟩
    rw [time_eq hs hi,hend] at hu'
    exact (congrArg Prod.fst hu').symm
  · rintro rfl
    exact ⟨0,h₀⟩

theorem next_hit (hs : s ∈ starts) (hc : PeriodicOrbit song.field C) (hx : (s,0) ∈ C) :
    (ret s,0) ∈ C := (endpoint hs) ▸ Section.flow_mem hc hx (time s)

theorem realize (hs : s ∈ starts) (hz : IsolatedZero displacement s) :
    ∃ C, LimitCycle song.field C ∧ SingleHit C s := by
  obtain ⟨C,hc,hx⟩ := periodic_at hs (sub_eq_zero.mp hz.1)
  have hp (u : ℝ) : Section.point (0:Point) u = (u,0) := by simp [Section.point]
  have he : (fun t => t+displacement t) = ret := by funext t; simp [displacement]
  refine ⟨C,Section.isolated_image (x := 0) hc hs isOpen_Ioo hz ?_ ?_ ?_ ?_ ?_,hx⟩
  · rw [hp]
    exact (axis_regular hs.1).ne'
  · simp only [hp]
    exact hx
  · rw [he]
    exact return_cont
  · rw [he]
    exact return_order.monotoneOn
  · intro t ht D hd
    rw [hp,hp,displacement,add_sub_cancel]
    exact next_hit ht hd

end Charts.Small
end PositiveCycles
