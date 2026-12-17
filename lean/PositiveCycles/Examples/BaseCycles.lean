/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Reflection
public import PositiveCycles.Geometry
import Mathlib.Tactic.Linarith

/-! # The eleven-reaction realization under distribution, trapping and isolation hypotheses

WholePlane proves the exact count directly.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

variable {S T : Orbit} {z : Point}

/-- An enclosed equilibrium can only be one of the two foci. -/
theorem focus_pair (zt : QuadraticTheory) (hc : LimitCycle baseField S)
    (hz : Surrounds baseField S z) : z = p ∨ z = q := by
  have hf := zt.focus _ z ⟨S,hc,hz⟩
  have hd : 0 < baseField.det z := by linarith [sq_nonneg (baseField.trace z)]
  rcases (equilibria _).mp hz.1 with hz|hz|hz|hz
  · exact Or.inl hz
  · exact Or.inr hz
  · rw [hz,saddles.2.2.1] at hd
    linarith [mu_pos]
  · rw [hz,saddles.2.2.2] at hd
    linarith [mu_pos]

theorem annulus_left (h : Annulus z) : z.1 < 3/2 := by
  have hx := (abs_le.mp (annulus_coords h).1).2
  unfold R at hx
  linarith

theorem inside_left (hs : S ⊆ K) (h : Inside S z) : z.1 < 3/2 := by
  have he := h.half_plane ⟨-1,0,3/2⟩ (by simp [Line.proper]) (by
    intro w hw
    simp only [Line.eval,Line.linear]
    linarith [annulus_left (hs hw)])
  simp only [Line.eval,Line.linear] at he
  linarith

theorem inside_right (hs : ∀ w ∈ T, Annulus (reflect w)) (h : Inside T z) :
    3/2 < z.1 := by
  have he := h.half_plane ⟨1,0,-3/2⟩ (by simp [Line.proper]) (by
    intro w hw
    have hw' := annulus_left (hs w hw)
    simp only [reflect] at hw'
    simp only [Line.eval,Line.linear]
    linarith)
  simp only [Line.eval,Line.linear] at he
  linarith

theorem both_surround (zt : QuadraticTheory)
    (hc : LimitCycle baseField S) (hd : LimitCycle baseField T)
    (hs : S ⊆ K) (ht : ∀ w ∈ T, Annulus (reflect w)) :
    Surrounds baseField S p ∧ Surrounds baseField T q := by
  obtain ⟨x,hx,-⟩ := zt.unique _ _ hc
  obtain ⟨y,hy,-⟩ := zt.unique _ _ hd
  constructor
  · rcases focus_pair zt hc hx with rfl|rfl
    · exact hx
    · have he := inside_left hs hx.2
      norm_num [q] at he
  · rcases focus_pair zt hd hy with rfl|rfl
    · have he := inside_right ht hy.2
      norm_num [p] at he
    · exact hy

theorem all_cycles (zt : QuadraticTheory) {F : Field} {x y : Point}
    (hF : FourReal F) (hne : x ≠ y) (hs : S ∈ Nest F x) (ht : T ∈ Nest F y)
    (D : Orbit) (hd : LimitCycle F D) : D = S ∨ D = T := by
  have hx : Occupied F x := ⟨S,hs⟩
  have hy : Occupied F y := ⟨T,ht⟩
  obtain ⟨w,hw,-⟩ := zt.unique F D hd
  rcases zt.atMostTwo F x y w hx hy ⟨D,hd,hw⟩ hne with rfl|rfl
  · exact Or.inl (zt.four _ _ _ hF hne hx hy ⟨hd,hw⟩ hs)
  · exact Or.inr (zt.four _ _ _ hF hne.symm hy hx ⟨hd,hw⟩ ht)

theorem eleven_cycles (zt : QuadraticTheory) (pb : BackwardTrapping)
    (iso : MultiplierIsolation) :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle baseField S ∧ PositiveCycle baseField T ∧
      Repelling baseField S ∧ Attracting baseField T ∧
      Surrounds baseField S p ∧ Surrounds baseField T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle baseField D → D = S ∨ D = T := by
  obtain ⟨S,hs,hS⟩ := first_repelling pb iso
  have ht := second_attracting iso hs
  have hT : ∀ w ∈ reflect '' S, Annulus (reflect w) := by
    rintro _ ⟨w,hw,rfl⟩
    rw [reflect_twice]
    exact hS hw
  obtain ⟨hp,hq⟩ := both_surround zt hs.1 ht.1 hS hT
  have hne : S ≠ reflect '' S := by
    intro h
    obtain ⟨γ,_,_,hγ⟩ := hs.1.1
    have h₀ : γ 0 ∈ S := hγ ▸ mem_range_self 0
    exact (separated _ (hS h₀)).2.2 (hT _ (h ▸ h₀))
  refine ⟨S,_,hne,⟨hs.1,fun z hz => (separated _ (hS hz)).1⟩,
    ⟨ht.1,?_⟩,hs,ht,hp,hq,fun _ => @hS _,hT,
    all_cycles zt four_simple.1 fixed_points.2.2 ⟨hs.1,hp⟩ ⟨ht.1,hq⟩⟩
  rintro _ ⟨w,hw,rfl⟩
  exact (separated _ (hS hw)).2.1

theorem eleven_network_cycles (zt : QuadraticTheory) (pb : BackwardTrapping)
    (iso : MultiplierIsolation) :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle (massAction eleven) S ∧ PositiveCycle (massAction eleven) T ∧
      Repelling (massAction eleven) S ∧ Attracting (massAction eleven) T ∧
      Surrounds (massAction eleven) S p ∧ Surrounds (massAction eleven) T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle (massAction eleven) D → D = S ∨ D = T := by
  rw [eleven_field]
  exact eleven_cycles zt pb iso

end PositiveCycles.Examples
