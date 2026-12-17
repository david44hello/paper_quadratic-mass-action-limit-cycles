/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Enclose
public import PositiveCycles.Examples.BaseCycles
import Mathlib.Tactic.Linarith

/-! # The exact pair in the second chart and the four real equilibria

The final implications derive exhaustion from the plane distribution
properties. WholePlane gives a separate proof of exhaustion.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

theorem eight_pair :
    ∃ k : ℝ, ExactEight k ∧ ∃ S T : Orbit, S ≠ T ∧
      PositiveCycle (massAction (eight k)) S ∧ PositiveCycle (massAction (eight k)) T ∧
      Repelling (massAction (eight k)) S ∧ Attracting (massAction (eight k)) T ∧
      chart k p ≠ chart k q ∧ Surrounds (massAction (eight k)) S (chart k p) ∧
      Surrounds (massAction (eight k)) T (chart k q) := by
  obtain ⟨k,hk⟩ := eight_exact
  refine ⟨k,hk,?_⟩
  rw [hk.field]
  obtain ⟨S,T,hne,-,-,hs,ht,hp,hq,hS,hT⟩ := eleven_pair
  have hb := (parameter_bounds hk.parameter.1.le hk.parameter.2.1.le).1.ne'
  have hf := chart_carries hb hk.transport
  have hg := chart_carries_back hb hk.transport
  have htr : ∀ z, (eightField k).trace (chartHomeo hb z) = baseField.trace z :=
    trace_chart (by linarith [hk.parameter.1]) hb
  have hrep := repelling_image hf hg htr hs
  have hatt := attracting_image hf hg htr ht
  refine ⟨chart k '' S,chart k '' T,(image_injective.mpr hk.left_inv.injective).ne hne,
    ⟨hrep.1,?_⟩,⟨hatt.1,?_⟩,hrep,hatt,hk.left_inv.injective.ne fixed_points.2.2,
    chart_surrounds hb hk.transport hp,chart_surrounds hb hk.transport hq⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hk.positive z (hS z hz)).1
  · rintro _ ⟨z,hz,rfl⟩
    simpa only [reflect_twice] using (hk.positive _ (hT z hz)).2

theorem chart_four {k : ℝ} (hk : ExactEight k) : FourReal (massAction (eight k)) := by
  classical
  rw [hk.field]
  have hb := (parameter_bounds hk.parameter.1.le hk.parameter.2.1.le).1.ne'
  obtain ⟨S,hs,he⟩ := four_simple.1
  refine ⟨S.image (chart k),by rwa [Finset.card_image_of_injective _ hk.left_inv.injective],?_⟩
  intro z
  rw [Finset.mem_image]
  constructor
  · intro hz
    refine ⟨chartInv k z,(he _).mp ?_,hk.right_inv z⟩
    have ht := hk.transport (chartInv k z)
    rw [hk.right_inv z,show (eightField k).eval z = 0 from hz] at ht
    have hh := congrArg (pull k) ht
    rw [pull_push hb] at hh
    exact hh.symm.trans (by simp [pull])
  · rintro ⟨x,hx,rfl⟩
    rw [Equilibrium,hk.transport,show baseField.eval x = 0 from (he _).mpr hx]
    simp [push]

theorem eleven_cycles_of_quadratic (zt : QuadraticTheory) :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle baseField S ∧ PositiveCycle baseField T ∧
      Repelling baseField S ∧ Attracting baseField T ∧
      Surrounds baseField S p ∧ Surrounds baseField T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle baseField D → D = S ∨ D = T := by
  obtain ⟨S,T,hne,hs,ht,hr,ha,hp,hq,hS,hT⟩ := eleven_pair
  exact ⟨S,T,hne,hs,ht,hr,ha,hp,hq,hS,hT,
    all_cycles zt four_simple.1 fixed_points.2.2 ⟨hs.1,hp⟩ ⟨ht.1,hq⟩⟩

theorem eleven_network_cycles_of_quadratic (zt : QuadraticTheory) :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle (massAction eleven) S ∧ PositiveCycle (massAction eleven) T ∧
      Repelling (massAction eleven) S ∧ Attracting (massAction eleven) T ∧
      Surrounds (massAction eleven) S p ∧ Surrounds (massAction eleven) T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle (massAction eleven) D → D = S ∨ D = T := by
  rw [eleven_field]
  exact eleven_cycles_of_quadratic zt

theorem eight_cycles_of_quadratic (zt : QuadraticTheory) :
    ∃ k : ℝ, ExactEight k ∧ ∃ S T : Orbit, S ≠ T ∧
      PositiveCycle (massAction (eight k)) S ∧ PositiveCycle (massAction (eight k)) T ∧
      Repelling (massAction (eight k)) S ∧ Attracting (massAction (eight k)) T ∧
      chart k p ≠ chart k q ∧ Surrounds (massAction (eight k)) S (chart k p) ∧
      Surrounds (massAction (eight k)) T (chart k q) ∧
      ∀ D : Orbit, LimitCycle (massAction (eight k)) D → D = S ∨ D = T := by
  obtain ⟨k,hk,S,T,hne,hs,ht,hr,ha,hpq,hp,hq⟩ := eight_pair
  exact ⟨k,hk,S,T,hne,hs,ht,hr,ha,hpq,hp,hq,
    all_cycles zt (chart_four hk) hpq ⟨hs.1,hp⟩ ⟨ht.1,hq⟩⟩

end PositiveCycles.Examples
