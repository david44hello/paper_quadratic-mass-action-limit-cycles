/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.TurnOrbit
public import PositiveCycles.Examples.FixedCharts
public import PositiveCycles.Ray
import Mathlib.Tactic.Linarith

/-! # The ray crossing identifies the enclosed equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

theorem first_inside {S : Orbit} (ho : PeriodicOrbit baseField S) (hs : S ⊆ K)
    (hr : ∃ u > (0:ℝ), fromLocal (u,0) ∈ S) : Inside S p := by
  apply Slices.left_ray (l := ⟨2,-1,0⟩) (σ := 1) (by simp [Line.proper]) ho (Or.inl rfl)
    (fun hp => ho.regular hp fixed_points.1) (by norm_num [p,Line.eval,Line.linear])
  · obtain ⟨u,hu,h⟩ := hr
    refine ⟨_,h,?_,?_⟩
    · simp only [Line.eval,Line.linear,fromLocal]
      ring
    · simp only [Slices.axis,fromLocal,p]
      linarith
  · intro z hz hline hray
    simp only [Line.eval,Line.linear] at hline
    simp only [Slices.axis,p] at hray
    have hx : 0 < z.1-1 := by linarith
    have hy : 2*z.1-z.2 = 0 := by linarith
    have hh := angular_pos (hs hz)
    simp only [angular,toLocal,hy,zero_mul,sub_zero] at hh
    simp only [Line.linear,one_mul,neg_one_mul]
    linarith [pos_of_mul_pos_right hh hx.le]

theorem eleven_pair :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle baseField S ∧ PositiveCycle baseField T ∧
      Repelling baseField S ∧ Attracting baseField T ∧
      Surrounds baseField S p ∧ Surrounds baseField T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) := by
  obtain ⟨S,hs,hS,hr⟩ := original_repeller
  have ht := second_attracting multiplier_isolation hs
  have hi := first_inside hs.1.1 hS hr
  have hj : Inside (reflect '' S) q := by
    have he : reflect p = q := by norm_num [reflect,p,q]
    rw [← he]
    exact inside_image reflection hi
  have hne : S ≠ reflect '' S := by
    intro he
    obtain ⟨z,hz⟩ := hs.1.1.nonempty
    exact (separated z (hS hz)).2.2 (hS (he.symm ▸ mem_image_of_mem reflect hz))
  refine ⟨S,_,hne,⟨hs.1,fun _ hz => (separated _ (hS hz)).1⟩,⟨ht.1,?_⟩,hs,ht,
    ⟨fixed_points.1,hi⟩,⟨fixed_points.2.1,hj⟩,fun _ hz => hS hz,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (separated _ (hS hw)).2.1
  · rintro _ ⟨w,hw,rfl⟩
    rw [reflect_twice]
    exact hS hw

theorem eleven_network_pair :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle (massAction eleven) S ∧ PositiveCycle (massAction eleven) T ∧
      Repelling (massAction eleven) S ∧ Attracting (massAction eleven) T ∧
      Surrounds (massAction eleven) S p ∧ Surrounds (massAction eleven) T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) := by
  rw [eleven_field]
  exact eleven_pair

end PositiveCycles.Examples
