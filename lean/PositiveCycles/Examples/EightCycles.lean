/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.BaseCycles
public import PositiveCycles.Examples.Conjugacy
import Mathlib.Tactic.Linarith

/-! # The eight-reaction realization under distribution, trapping and isolation hypotheses

WholePlane proves the exact count directly.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

theorem eight_cycles (zt : QuadraticTheory) (pb : BackwardTrapping)
    (iso : MultiplierIsolation) :
    ∃ k : ℝ, ExactEight k ∧ ∃ S T : Orbit, S ≠ T ∧
      PositiveCycle (massAction (eight k)) S ∧ PositiveCycle (massAction (eight k)) T ∧
      Repelling (massAction (eight k)) S ∧ Attracting (massAction (eight k)) T ∧
      chart k p ≠ chart k q ∧ Surrounds (massAction (eight k)) S (chart k p) ∧
      Surrounds (massAction (eight k)) T (chart k q) ∧
      ∀ D : Orbit, LimitCycle (massAction (eight k)) D → D = S ∨ D = T := by
  obtain ⟨k,hk⟩ := eight_exact
  refine ⟨k,hk,?_⟩
  rw [hk.field]
  obtain ⟨S,T,hne,-,-,hs,ht,hp,hq,hS,hT,hall⟩ := eleven_cycles zt pb iso
  have hb := (parameter_bounds hk.parameter.1.le hk.parameter.2.1.le).1.ne'
  have hf := chart_carries hb hk.transport
  have hg := chart_carries_back hb hk.transport
  have htr : ∀ z, (eightField k).trace (chartHomeo hb z) = baseField.trace z :=
    trace_chart (by linarith [hk.parameter.1]) hb
  have hrep := repelling_image hf hg htr hs
  have hatt := attracting_image hf hg htr ht
  refine ⟨chart k '' S,chart k '' T,(image_injective.mpr hk.left_inv.injective).ne hne,
    ⟨hrep.1,?_⟩,⟨hatt.1,?_⟩,hrep,hatt,hk.left_inv.injective.ne fixed_points.2.2,
    chart_surrounds hb hk.transport hp,chart_surrounds hb hk.transport hq,
    exhaustive_image hf hg hall⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hk.positive z (hS z hz)).1
  · rintro _ ⟨z,hz,rfl⟩
    simpa only [reflect_twice] using (hk.positive _ (hT z hz)).2

end PositiveCycles.Examples
