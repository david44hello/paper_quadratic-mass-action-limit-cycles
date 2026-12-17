/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.LogDeform
public import PositiveCycles.Examples.LeastPeriod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Deforming the velocity loop to the half-period secants -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace ChordZero

open Set Slices MeasureTheory

variable {G : Field} {γ : ℝ → Point} {T : ℝ}

def average (G : Field) (γ : ℝ → Point) (s t : ℝ) : Point :=
  ∫ u in (0:ℝ)..1, G.eval (γ (t+u*s))

theorem average_continuous (h : PeriodicSolution G γ T) :
    Continuous (Function.uncurry (average G γ)) := by
  let V := fun z : ℝ × ℝ => fun u : ℝ => G.eval (γ (z.2+u*z.1))
  have hv : Continuous (Function.uncurry V) := by
    have hγ := h.continuous
    have hf := G.smooth.continuous
    unfold Function.uncurry V
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hv 0 1

theorem average_periodic (h : PeriodicSolution G γ T) (s : ℝ) :
    Function.Periodic (average G γ s) T := by
  intro t
  have he (u : ℝ) : γ (t+T+u*s) = γ (t+u*s) := by rw [add_right_comm,h.2.1]
  simp only [average,he]

theorem average_zero (G : Field) (γ : ℝ → Point) (t : ℝ) :
    average G γ 0 t = G.eval (γ t) := by simp [average]

theorem secant (h : PeriodicSolution G γ T) (s t : ℝ) :
    s • average G γ s t = γ (t+s) - γ t := by
  have hd (u : ℝ) : HasDerivAt (fun v => γ (t+v*s)) (s • G.eval (γ (t+u*s))) u := by
    simpa only [one_mul] using!
      (h.2.2.1 (t+u*s)).scomp u (((hasDerivAt_id' u).mul_const s).const_add t)
  have hc : Continuous (fun u : ℝ => s • G.eval (γ (t+u*s))) := by
    have hγ := h.continuous
    have hf := G.smooth.continuous
    fun_prop
  rw [average,← intervalIntegral.integral_smul]
  simpa only [zero_mul,one_mul,add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hc.intervalIntegrable 0 1 (μ := volume))

theorem tangent_no_log (h : PeriodicSolution G γ T)
    (hm : ∀ s ∈ Ioo 0 T, ∀ t, γ (t+s) ≠ γ t) :
    ¬ LogLoop (fun t => plane (G.eval (γ t))) T := by
  let u := fun s t => plane (average G γ s t)
  have hn (s : ℝ) (hs : s ∈ Icc 0 (T/2)) (t : ℝ) : u s t ≠ 0 := by
    intro hz
    have ha : average G γ s t = 0 := plane_injective (show plane _ = plane 0 from hz)
    rcases hs.1.eq_or_lt with rfl|hp
    · have ho : PeriodicOrbit G (range γ) := ⟨γ,T,h,rfl⟩
      rw [average_zero] at ha
      exact ho.regular (mem_range_self _) ha
    · have he := secant h s t
      rw [ha,smul_zero] at he
      exact hm s ⟨hp,by linarith [hs.2,h.1]⟩ t (sub_eq_zero.mp he.symm)
  have he := transfer_log (u := u) (plane_continuous.comp (average_continuous h))
    (fun s => (average_periodic h s).comp plane) h.1 (by linarith [h.1]) hn
  intro hl
  apply antipodal (u := u (T/2)) (T := T) _ (he.mp (by simpa only [u,average_zero] using hl))
  intro t
  have hs : average G γ (T/2) (t+T/2) = -average G γ (T/2) t := by
    apply smul_right_injective Point (show T/2 ≠ 0 by linarith [h.1])
    dsimp only
    rw [smul_neg,secant h,secant h,add_assoc,add_halves,h.2.1,neg_sub]
  unfold u
  rw [hs]
  rfl

end ChordZero

end PositiveCycles.Examples
