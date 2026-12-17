/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Slots
import Mathlib.Tactic.Ring

/-! # Rank and positive fluxes are unaffected by the two empty slots -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

open Examples

variable {d : Diagram} {N : Network}

theorem rank_iff (hn : Represents d N) :
    RankTwo d ↔ ∃ a ∈ N, ∃ b ∈ N, cross (ExampleLinks.vector a) (ExampleLinks.vector b) ≠ 0 := by
  constructor
  · rintro ⟨i,j,h⟩
    have hi : i ∈ active d := by
      by_contra ha
      exact h (by rw [inactive ha]; simp [cross])
    have hj : j ∈ active d := by
      by_contra ha
      exact h (by rw [inactive ha]; simp [cross])
    obtain ⟨a,ha,rfl⟩ := hn.preimage hi
    obtain ⟨b,hb,rfl⟩ := hn.preimage hj
    exact ⟨a,ha,b,hb,by rwa [hn.vector ha,hn.vector hb]⟩
  rintro ⟨a,ha,b,hb,h⟩
  rw [hn.vector ha,hn.vector hb] at h
  exact ⟨_,_,h⟩

theorem weighted (hn : Represents d N) (k : Reaction → ℝ) (r : Site → ℝ)
    (hr : ∀ a ∈ N, r (slot a) = k a) :
    (N.map fun a => k a • ExampleLinks.vector a).sum = ∑ i, r i • column d i := by
  let v := fun i => r i • column d i
  have he : (N.map fun a => k a • ExampleLinks.vector a) = N.map (v ∘ slot) := by
    apply List.map_congr_left
    intro a ha
    rw [hn.vector ha,← hr a ha]
    rfl
  rw [he,hn.sum v]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [v,inactive hi])

theorem kernel_iff (hn : Represents d N) :
    Kernel d ↔ ∃ k : Reaction → ℝ, (∀ a ∈ N, 0 < k a) ∧
      (N.map fun a => k a • ExampleLinks.vector a).sum = 0 := by
  constructor
  · rintro ⟨r,hr,he⟩
    exact ⟨r ∘ slot,fun _ _ => hr _,(weighted hn _ r (fun _ _ => rfl)).trans he⟩
  rintro ⟨k,hk,he⟩
  obtain ⟨r,hr,h⟩ := hn.rates hk
  exact ⟨r,hr,(weighted hn k r h).symm.trans he⟩

end Census
end PositiveCycles
