/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Focal
public import PositiveCycles.Inputs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PositiveCycles.Examples.Multiplier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common first integral for both vanishing focal coefficients

Clamping the argument of the weight outside the strip x < 1/4
gives a continuous integrand globally. All derivatives involving that
weight are taken strictly inside the strip.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Focal
open Examples Real

open Metric
variable {α β : ℝ} {z v : Point} {γ : ℝ → Point} {r t T : ℝ}

def Center (f : Field) : Prop :=
  Equilibrium f 0 ∧ ∀ U ∈ 𝓝 (0 : Point), ∀ᶠ z in 𝓝[≠] (0 : Point),
    ∃ C, PeriodicOrbit f C ∧ z ∈ C ∧ C ⊆ U ∧ Inside C 0

def weight (β x : ℝ) := exp (-(1+β)*log (1-2*min x (1/4)))
def density (β x : ℝ) := weight β x * (x-x^2)
def prim (β x : ℝ) := ∫ s in (0:ℝ)..x, density β s
def integral (α β : ℝ) (z : Point) :=
  prim β z.1 + (weight β z.1 * (1-2*z.1)) * z.2^2/2 - α*z.2^3/3

theorem weight_pos (β x : ℝ) : 0 < weight β x := exp_pos _

theorem weight_cont (β : ℝ) : Continuous (weight β) := by
  have hn (x : ℝ) : 1-2*min x (1/4) ≠ 0 := by linarith [min_le_right x (1/4)]
  unfold weight
  fun_prop (disch := exact hn _)

theorem density_cont (β : ℝ) : Continuous (density β) :=
  (weight_cont β).mul (continuous_id.sub (continuous_id.pow 2))

theorem prim_deriv (β x : ℝ) : HasDerivAt (prim β) (density β x) x := by
  have hc := density_cont β
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem integral_cont (α β : ℝ) : Continuous (integral α β) := by
  have hc : Continuous (prim β) := continuous_iff_continuousAt.mpr fun x =>
    (prim_deriv β x).continuousAt
  have hw := weight_cont β
  unfold integral
  fun_prop

@[simp] theorem integral_zero (α β : ℝ) : integral α β 0 = 0 := by
  simp [integral, prim]

theorem weighted_deriv (β : ℝ) {x : ℝ} (hx : x < 1/4) :
    HasDerivAt (fun s => weight β s * (1-2*s)) (2*β*weight β x) x := by
  have hn : 1-2*x ≠ 0 := by linarith
  have hd := ((hasDerivAt_id' x).const_mul 2).const_sub 1
  have hw := (((hd.log hn).const_mul (-(1+β))).exp).mul hd
  apply HasDerivAt.congr_of_eventuallyEq _ (show (fun s => weight β s * (1-2*s)) =ᶠ[𝓝 x]
    (fun s => exp (-(1+β)*log (1-2*s)) * (1-2*s)) by
      filter_upwards [gt_mem_nhds hx] with u hu
      simp only [weight, min_eq_left hu.le])
  convert hw using 1
  simp only [weight, min_eq_left hx.le]
  field_simp
  ring

theorem weight_cancel (h : α = 0 ∨ β = -1) (x : ℝ) : α * weight β x = α := by
  rcases h with rfl | rfl <;> simp [weight]

theorem integral_deriv (h : α = 0 ∨ β = -1) (hd : HasDerivAt γ v t)
    (hx : (γ t).1 < 1/4) :
    HasDerivAt (integral α β ∘ γ)
      (weight β (γ t).1 * cross v ((system α β).eval (γ t))) t := by
  have hu := vel_fst hd
  have hv := vel_snd hd
  have hp := (prim_deriv β _).comp t hu
  have hw := (weighted_deriv β hx).comp t hu
  have hi := (hp.add ((hw.mul (hv.pow 2)).div_const 2)).sub
    (((hv.pow 3).const_mul α).div_const 3)
  convert hi using 1
  · rfl
  simp only [Function.comp_apply, system, Field.eval, Quad.eval, cross, density]
  norm_num
  linear_combination -v.2*(γ t).2^2 * weight_cancel h (γ t).1

end Focal
end PositiveCycles
