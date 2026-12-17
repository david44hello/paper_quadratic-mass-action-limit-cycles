/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SectionSigns
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Integrating the determinant over repeated traversals

The same initial variation is zero for the entire flight. A further
turn scales earlier contributions by the exponential multiplier and
adds a fresh forcing integral.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Transversal

open Variation Examples.Isolation

variable {f : Field} {γ : ℝ → Point} {P T : ℝ} {v : Point}

private theorem expand_integral (h : PeriodicSolution f γ P) (H : Field) (t : ℝ) :
    integral f H γ t = Real.exp (logMultiplier f γ t) *
      (∫ s in (0:ℝ)..t, weighted f H γ s) := by
  rw [← intervalIntegral.integral_const_mul,integral]
  apply intervalIntegral.integral_congr
  intro s _
  have hi (x y : ℝ) := (continuous_trace h).intervalIntegrable x y (μ := MeasureTheory.volume)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t)
  simp only [weighted,force,logMultiplier,← mul_assoc,← Real.exp_add]
  rw [← hadd]
  ring_nf

private theorem split_after (h : PeriodicSolution f γ P) (H : Field) (t : ℝ) :
    integral f H γ (t+P) = Real.exp (logMultiplier f γ t) * integral f H γ P +
      integral f H γ t := by
  let W := weighted f H γ
  have hi (a b : ℝ) : IntervalIntegrable W MeasureTheory.volume a b :=
    (weighted_continuous h H).intervalIntegrable a b
  have hW (s : ℝ) : W (s+P) = Real.exp (-logMultiplier f γ P) * W s := by
    simp only [W,weighted,force,h.2.1 s,period_sum h s,neg_add,Real.exp_add,mul_assoc]
  have ha := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := t) W P
  simp only [hW, intervalIntegral.integral_const_mul, zero_add] at ha
  rw [expand_integral h H (t+P),expand_integral h H P, expand_integral h H t,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 P) (hi P (t+P)),
    ← ha,period_sum h t,Real.exp_add,Real.exp_neg]
  unfold W
  have he := Real.exp_ne_zero (logMultiplier f γ P)
  generalize Real.exp (logMultiplier f γ P) = a at *
  field_simp

private theorem multiple_log (h : PeriodicSolution f γ P) (n : ℕ) :
    Real.exp (logMultiplier f γ (n*P)) = Real.exp (logMultiplier f γ P) ^ n := by
  induction n with
  | zero => simp [logMultiplier]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,period_sum h,Real.exp_add,ih,pow_succ']

theorem repeated (h : PeriodicSolution f γ P) (n : ℕ) (H : Field) :
    integral f H γ (n*P) =
      (∑ j ∈ Finset.range n, Real.exp (logMultiplier f γ P) ^ j) * integral f H γ P := by
  induction n with
  | zero => simp [integral]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,split_after h,multiple_log h,ih,Finset.sum_range_succ]
    ring

end Transversal

end Coverage
end PositiveCycles
