/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Normal
public import PositiveCycles.Examples.Multiplier
public import PositiveCycles.OrbitFacts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # A periodic weight built from speed and the trace integral -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Isolation

open MeasureTheory Set

def meanTrace (F : Field) (γ : ℝ → Point) (T : ℝ) := logMultiplier F γ T / T

def phase (F : Field) (γ : ℝ → Point) (T t : ℝ) :=
  2 * (meanTrace F γ T * t - logMultiplier F γ t)

def weight (F : Field) (γ : ℝ → Point) (T t : ℝ) :=
  Real.exp (phase F γ T t) * square (F.eval (γ t))

variable {F : Field} {γ : ℝ → Point} {T t : ℝ}

theorem continuous_trace (h : PeriodicSolution F γ T) :
    Continuous (fun s => F.trace (γ s)) := by
  have := h.continuous
  unfold Field.trace Quad.dx Quad.dy
  fun_prop

theorem period_sum (h : PeriodicSolution F γ T) (t : ℝ) :
    logMultiplier F γ (t+T) = logMultiplier F γ T + logMultiplier F γ t := by
  let f := fun s => F.trace (γ s)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    (continuous_trace h).intervalIntegrable a b
  have hh := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := t) f T
  simp only [f,h.2.1 _,zero_add] at hh
  rw [logMultiplier,logMultiplier,logMultiplier,hh]
  exact (intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (t+T))).symm

theorem periodic_weight (h : PeriodicSolution F γ T) : Function.Periodic (weight F γ T) T := by
  intro t
  have he : phase F γ T (t+T) = phase F γ T t := by
    rw [phase,phase,period_sum h t,mul_add,meanTrace,div_mul_cancel₀ _ h.1.ne']
    ring
  rw [weight,weight,he,h.2.1 t]

theorem weight_pos (h : PeriodicSolution F γ T) (t : ℝ) : 0 < weight F γ T t := by
  have ho : PeriodicOrbit F (range γ) := ⟨γ,T,h,rfl⟩
  exact mul_pos (Real.exp_pos _) (square_pos (ho.regular (mem_range_self t)))

theorem trace_deriv (h : PeriodicSolution F γ T) (t : ℝ) :
    HasDerivAt (logMultiplier F γ) (F.trace (γ t)) t := by
  have hc := continuous_trace h
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem quad_deriv (f : Quad) {w : Point} (h : HasDerivAt γ w t) :
    HasDerivAt (f.eval ∘ γ) (f.slope (γ t) w) t := by
  have hx := vel_fst h
  have hy := vel_snd h
  have h₁ := ((hx.const_mul f.x).const_add f.c).add (hy.const_mul f.y)
  have h₂ := ((h₁.add ((hx.pow 2).const_mul f.xx)).add ((hx.const_mul f.xy).mul hy)).add
    ((hy.pow 2).const_mul f.yy)
  convert h₂ using 1
  · rfl
  unfold Quad.slope Quad.dx Quad.dy
  norm_num
  ring

theorem speed_deriv (h : PeriodicSolution F γ T) (t : ℝ) :
    HasDerivAt (fun s => square (F.eval (γ s)))
      (2*inner₂ (F.eval (γ t)) (jac F (γ t) (F.eval (γ t)))) t := by
  have hp := quad_deriv F.P (h.2.2.1 t)
  have hq := quad_deriv F.Q (h.2.2.1 t)
  convert (hp.mul hp).add (hq.mul hq) using 1
  · rfl
  simp only [inner₂,Field.eval,jac,Function.comp_apply]
  ring

theorem weight_deriv (h : PeriodicSolution F γ T) (t : ℝ) :
    HasDerivAt (weight F γ T)
      (2*Real.exp (phase F γ T t) * growth F (meanTrace F γ T) (γ t)) t := by
  have hd : HasDerivAt (phase F γ T)
      (2*(meanTrace F γ T - F.trace (γ t))) t := by
    have hh :=
      ((((hasDerivAt_id' t).const_mul (meanTrace F γ T)).sub (trace_deriv h t)).const_mul 2)
    rw [mul_one] at hh
    exact hh
  convert hd.exp.mul (speed_deriv h t) using 1
  · rfl
  unfold growth
  ring

end Isolation

end PositiveCycles.Examples
