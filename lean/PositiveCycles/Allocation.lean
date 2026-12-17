/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ClassicalBounds
public import PositiveCycles.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Allocating the cycles from a single section hit -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

variable {a : Data} {C : Orbit}

theorem misses_line (ha : Family a) (hc : PeriodicOrbit a.field C) :
    ∀ z ∈ C, (nullcline a).eval z ≠ 0 := by
  have hn (z) (hz : (nullcline a).eval z = 0) :
      (nullcline a).linear (a.field.eval z) < 0 := by
    have hq : a.field.Q.eval z = 0 := by rw [second_factor, hz, mul_zero]
    simp only [nullcline, Line.linear, Field.eval, hq, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg ha.parameters.2 (nullcline_negative ha hz)
  obtain ⟨γ, T, hg, rfl⟩ := hc
  rintro _ ⟨t, rfl⟩ ht
  obtain ⟨-, u, hu, hu'⟩ := Slices.both_signs
    ((nullcline a).continuous_eval.comp hg.continuous) (hg.2.1.comp (nullcline a).eval)
    hg.1 (x := t) ht (fun s => (nullcline a).derivative (hg.2.2.1 s))
    (fun s hs => (hn (γ s) hs).ne)
  exact (hn _ hu).not_gt hu'

theorem same_side (ha : Family a) (hc : PeriodicOrbit a.field C)
    {x y : Point} (hx : x ∈ C) (hy : y ∈ C) (hp : 0 < (nullcline a).eval x) :
    0 < (nullcline a).eval y := by
  have hpre : IsPreconnected C := by
    obtain ⟨γ, T, hg, rfl⟩ := hc
    exact isPreconnected_range hg.continuous
  by_contra! hn
  obtain ⟨z, hz, he⟩ := hpre.intermediate_value hy hx (nullcline a).continuous_eval.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hn, hp.le⟩)
  exact misses_line ha hc _ hz he

theorem small_section (ha : Family a) (hc : LimitCycle a.field C)
    {y : ℝ} (hy : 0 < y) (hk : y < a.k) (hit : (0,y) ∈ C) : C ∈ Nest a.field 0 := by
  have he := ((classical_roots a ha).2.2.2 0).mpr (Or.inl rfl)
  have hpos : 0 < (nullcline a).eval (0,y) := by
    have hm := (lt_div_iff₀ (zero_lt_one.trans ha.parameters.1)).mp hk
    simp only [nullcline, Line.eval, Line.linear]
    linarith
  refine ⟨hc, he, Slices.left_ray (l := ⟨1,0,0⟩) (Or.inl one_ne_zero) hc.1
    (Or.inr rfl) (fun hz => hc.1.regular hz he) (by simp [Line.eval, Line.linear])
    ⟨(0,y), hit, by simp [Line.eval, Line.linear], by simpa [Slices.axis] using hy⟩ ?_⟩
  rintro ⟨x, t⟩ ht hx ht'
  simp [Line.eval, Line.linear] at hx
  subst x
  have h := same_side ha hc.1 hit ht hpos
  simp only [nullcline, Line.eval, Line.linear] at h
  have hb : 0 < t := by simpa [Slices.axis] using ht'
  have hu : t < 1 := by nlinarith [ha.parameters.1]
  simp [Line.linear, Data.field, Field.eval, Quad.eval]
  nlinarith [mul_pos hb (sub_pos.mpr hu)]

theorem large_section (ha : Family a) (hc : LimitCycle a.field C)
    {y : ℝ} (hk : a.k < y) (hy : y < 1) (hit : (0,y) ∈ C) : C ∈ Nest a.field (0,1) := by
  have he := ((classical_roots a ha).2.2.2 (0,1)).mpr (Or.inr rfl)
  have hneg : (nullcline a).eval (0,y) < 0 := by
    have hm := (div_lt_iff₀ (zero_lt_one.trans ha.parameters.1)).mp hk
    simp only [nullcline, Line.eval, Line.linear]
    linarith
  refine ⟨hc, he, Slices.left_ray (l := ⟨-1,0,0⟩) (Or.inl (neg_ne_zero.mpr one_ne_zero))
    hc.1 (Or.inl rfl) (fun hz => hc.1.regular hz he) (by simp [Line.eval, Line.linear])
    ⟨(0,y), hit, by simp [Line.eval, Line.linear], by simpa [Slices.axis] using hy⟩ ?_⟩
  rintro ⟨x, t⟩ ht hx ht'
  simp [Line.eval, Line.linear] at hx
  subst x
  have h : (nullcline a).eval (0,t) ≤ 0 :=
    le_of_not_gt fun h => hneg.not_gt (same_side ha hc.1 ht hit h)
  simp only [nullcline, Line.eval, Line.linear] at h
  have hb : 0 < t := by nlinarith [ha.parameters.1]
  have hu : t < 1 := by simpa [Slices.axis] using ht'
  simp [Line.linear, Data.field, Field.eval, Quad.eval]
  nlinarith [mul_pos hb (sub_pos.mpr hu)]

end Charts
end PositiveCycles
