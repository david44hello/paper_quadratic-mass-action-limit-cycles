/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.ClosedArc
public import PositiveCycles.Examples.Stationary

/-! # Periodic orbits from the angular graph in the two charts -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Turn

namespace Frame

variable {c : Frame} {G : Field}

theorem orbit_from_turn (hc : c.smooth) (h : c.controls G) (hw : c.spins G) :
    ∃ S : Orbit, PeriodicOrbit G S ∧ S ⊆ c.e '' K ∧ ∃ u > (0:ℝ), c.ray u ∈ S := by
  obtain ⟨u,hu,hx,T,hT,γ,hγ,he⟩ := closed_arc hc h hw
  have hne : (reverseField G).eval (c.ray u) ≠ 0 := by
    rw [reverse_eval,neg_ne_zero]
    intro h₀
    apply (bounds h hx).1
    rw [h₀,c.zero]
  obtain ⟨η,hη,h₀,hr⟩ := repeat_segment hT hγ he hne
  have hh := of_reverse_solution hη
  have hs := hγ.stays (compact_K.image c.e.continuous) (backward_inward h) hx
  refine ⟨_,⟨_,_,hh,rfl⟩,?_,u,hu,T,by simp only [sub_self,h₀]⟩
  rintro _ ⟨s,rfl⟩
  exact hs.image_subset (hr (mem_range_self (T-s)))

theorem repeller_from_turn (hc : c.smooth) (h : c.controls G) (hw : c.spins G) :
    ∃ S : Orbit, Repelling G S ∧ S ⊆ c.e '' K ∧ ∃ u > (0:ℝ), c.ray u ∈ S := by
  obtain ⟨S,⟨γ,T,hγ,rfl⟩,hs,hr⟩ := orbit_from_turn hc h hw
  have hp := multiplier h hγ hs
  exact ⟨_,⟨multiplier_isolation _ _ _ hγ hp.ne',γ,T,hγ,rfl,hp⟩,hs,hr⟩

end Frame

def original : Frame where
  e := Homeomorph.refl Point
  L := id
  cont := continuous_id
  zero := rfl
  odd := fun _ => rfl
  deriv := fun h => h

theorem original_repeller : ∃ S : Orbit, Repelling baseField S ∧ S ⊆ K ∧
    ∃ u > (0:ℝ), fromLocal (u,0) ∈ S := by
  have hc : original.smooth := ⟨contDiff_id,contDiff_id⟩
  have h : original.controls baseField := strict_base
  have hw : original.spins baseField := fun _ hz => angular_pos hz
  obtain ⟨S,hs,hS,hr⟩ := Frame.repeller_from_turn hc h hw
  change S ⊆ id '' K at hS
  rw [image_id] at hS
  simp only [Frame.ray,original,Homeomorph.refl_apply] at hr
  exact ⟨S,hs,hS,hr⟩

theorem annulus_repeller : ∃ S : Orbit, Repelling baseField S ∧ S ⊆ K := by
  obtain ⟨S,hS,hs,-⟩ := original_repeller
  exact ⟨S,hS,hs⟩

end PositiveCycles.Examples
