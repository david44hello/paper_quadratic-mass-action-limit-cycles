/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Rotate
public import PositiveCycles.Far.Walls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Necessary half-plane inequalities on every orbit surrounding the origin -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

variable {C : Orbit} {z : Point}

def HasHit (C : Orbit) := ∃ x ∈ starts, (x,0) ∈ C

theorem enters (hc : PeriodicOrbit song.field C) (hz : z ∈ C) (hi : inner z) : HasHit C := by
  obtain ⟨γ,T,hγ,rfl⟩ := hc
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨hg,he⟩ := Section.shifted hγ u
  rw [HasHit,← he]
  exact disk_hit hg (by simpa using hi)

theorem horizontal (h : Inside C 0) : ∃ x > (0:ℝ), (x,0) ∈ C := by
  obtain ⟨x,hx,hc⟩ := h.hit (1,0) (by simp)
  have he : (x,(0:ℝ)) ∈ C := by simpa using hc
  exact ⟨x,hx.lt_of_ne (fun heq => h.1 (by rw [← heq] at he; exact he)),he⟩

def w (z : Point) := 1+z.1-song.M*z.2

theorem w_pos (hc : C ∈ Nest song.field 0) (hz : z ∈ C) : 0 < w z := by
  obtain ⟨x,hx,he⟩ := horizontal hc.2.2
  have hp : 0 < (nullcline song).eval (x,0) := by
    simp only [nullcline,Line.eval,Line.linear,song]
    linarith
  have hu := same_side song_family hc.1.1 he hz hp
  simp only [nullcline,Line.eval,Line.linear,song,w] at hu ⊢
  linarith

def inclined : Line := ⟨-1/30,1,-1/24⟩

theorem strict_cut (z : Point) (he : inclined.eval z = 0) :
    0 < inclined.linear (song.field.eval z) := by
  have hy : z.2 = 1/24+z.1/30 := by
    simp only [inclined,Line.eval,Line.linear] at he
    linarith
  rw [Far.field]
  simp only [inclined,Line.linear,hy]
  linarith only [Far.tilt z.1]

theorem below (hc : C ∈ Nest song.field 0) (hz : z ∈ C) : z.2 < 1/24+z.1/30 := by
  obtain ⟨x,hx,he⟩ := horizontal hc.2.2
  have hn : inclined.eval (x,0) < 0 := by
    simp only [inclined,Line.eval,Line.linear]
    linarith
  suffices h : inclined.eval z < 0 by
    simp only [inclined,Line.eval,Line.linear] at h
    linarith
  by_contra! hp
  obtain ⟨γ,T,hγ,rfl⟩ := hc.1.1
  obtain ⟨s,hs⟩ := he
  obtain ⟨t,rfl⟩ := hz
  have hu := inclined.continuous_eval.comp hγ.continuous
  obtain ⟨a,ha⟩ := intermediate_value_univ s t hu
    (show (0:ℝ) ∈ Icc (inclined.eval (γ s)) (inclined.eval (γ t)) from
      ⟨by rw [hs]; exact hn.le,hp⟩)
  obtain ⟨⟨u,hh,hu'⟩,_⟩ := Slices.both_signs hu (hγ.2.1.comp inclined.eval) hγ.1 ha
    (fun u => inclined.derivative (hγ.2.2.1 u)) (fun _ he => (strict_cut _ he).ne')
  exact hu'.not_gt (strict_cut _ hh)

end Charts.Origin
end PositiveCycles
