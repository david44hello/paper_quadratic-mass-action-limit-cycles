/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Stability.Definitions
public import PositiveCycles.SectionBase
public import PositiveCycles.Examples.Weight
public import PositiveCycles.Examples.Focus
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # The trace average is independent of the starting phase and period -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Stability

open Section LocalFlow Examples

variable {f : Field} {γ : ℝ → Point} {T P : ℝ}

theorem log_shift (h : PeriodicSolution f γ T) (u : ℝ) :
    logMultiplier f (fun t => γ (t+u)) T = logMultiplier f γ T := by
  let g := fun s => f.trace (γ s)
  have hi (a b : ℝ) : IntervalIntegrable g MeasureTheory.volume a b :=
    (Isolation.continuous_trace h).intervalIntegrable a b
  have ha := intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u (u+T))
  have hb := Isolation.period_sum h u
  unfold logMultiplier at hb ⊢
  rw [intervalIntegral.integral_comp_add_right g u,zero_add,add_comm T u]
  exact add_left_cancel (ha.trans (hb.trans (add_comm _ _)))

/-- Subtract the drift to get a periodic primitive. At its maximum neither a forward
nor a backward shift by a second period can increase its value. -/
theorem log_period (h : PeriodicSolution f γ T) (hp : PeriodicSolution f γ P) :
    logMultiplier f γ P = logMultiplier f γ T / T * P := by
  let B := logMultiplier f γ
  let H := fun t => B t - B T / T * t
  have hadd (t : ℝ) : B (t+P) = B P + B t := Isolation.period_sum hp t
  have hc : Continuous B :=
    continuous_iff_continuousAt.mpr fun t => (Isolation.trace_deriv h t).continuousAt
  have hh : Continuous H := hc.sub (continuous_const.mul continuous_id)
  have hper : Function.Periodic H T := by
    intro t
    have he : B (t+T) = B T + B t := Isolation.period_sum h t
    unfold H
    rw [he,mul_add,div_mul_cancel₀ _ h.1.ne']
    linarith
  obtain ⟨_,⟨s,rfl⟩,hm⟩ := (hper.compact_of_continuous h.1.ne' hh).exists_isMaxOn
    (range_nonempty _) continuous_id.continuousOn
  have h₁ : H (s+P) ≤ H s := hm (mem_range_self _)
  have h₂ : H (s-P) ≤ H s := hm (mem_range_self _)
  have h₃ := hadd (s-P)
  rw [sub_add_cancel] at h₃
  unfold H at h₁ h₂
  rw [hadd,mul_add] at h₁
  rw [mul_sub] at h₂
  change B P = B T / T * P
  linarith

/-- One traversal starting at a downward crossing of a horizontal line. -/
structure Traversal (f : Field) (γ : ℝ → Point) (T : ℝ) : Prop where
  orbit : PeriodicSolution f γ T
  down : (f.eval (γ 0)).2 < 0
  least : ∀ s ∈ Ioo 0 T, γ s ≠ γ 0

theorem traversal (h : PeriodicSolution f γ T) :
    ∃ η P, Traversal f η P ∧ range η = range γ ∧
      logMultiplier f η P = logMultiplier f γ T / T * P := by
  obtain ⟨_,_,hp⟩ := enclosed (show PeriodicOrbit f (range γ) from ⟨γ,T,h,rfl⟩)
  obtain ⟨u,hu⟩ := downward h hp
  obtain ⟨hs,hr⟩ := shifted h u
  obtain ⟨P,hp',hleast⟩ := ChordZero.least_period hs
  refine ⟨_,P,⟨hp',by simpa using hu,fun s h' => by simpa using hleast s h' 0⟩,hr,?_⟩
  rw [log_period hs hp',log_shift h]

end Stability
end PositiveCycles
