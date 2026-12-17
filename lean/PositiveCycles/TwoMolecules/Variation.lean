/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TwoMolecules.Weight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Variation of the flux from a fixed point to a moving point -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace TwoMolecules

open Examples MeasureTheory
open Examples.Flux (Pair mix diff integral_deriv deriv_mix)

variable (f : Field) (e : ℝ)

def integrand (z : Pair) (s : ℝ) := form f e (mix z s) (diff z)
def flux (z : Pair) := ∫ s in (0:ℝ)..1, integrand f e z s
def changeRate (z v : Pair) (s : ℝ) := rate f e (mix z s) (diff z) (mix v s) (diff v)
def boundaryRate (z v : Pair) (s : ℝ) := rate f e (mix z s) (mix v s) (diff z) (diff v)
def density (z v : Pair) (s : ℝ) := divergence f e (mix z s) * cross (mix v s) (diff z)

variable {e} (he : 0 < e)
include he

theorem integrand_smooth : ContDiff ℝ 1 (Function.uncurry (integrand f e)) := by
  have hw := weight_smooth he
  unfold Function.uncurry integrand form cross Field.eval Quad.eval mix diff
  fun_prop

theorem flux_cont : Continuous (flux f e) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (integrand_smooth f he).continuous 0 1

theorem rate_cont :
    Continuous (fun p : (Point × Point) × (Point × Point) => rate f e p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hw := (weight_smooth he).continuous
  have hd := change_cont he
  unfold rate du cross Isolation.jac Quad.slope Quad.dx Quad.dy Field.eval Quad.eval
  fun_prop

theorem change_continuous (z v : Pair) : Continuous (changeRate f e z v) := by
  have hc : Continuous (fun s => ((mix z s,diff z),(mix v s,diff v))) := by unfold mix; fun_prop
  have ht := (rate_cont f he).comp hc
  unfold changeRate
  simpa only [Function.comp_def] using ht

theorem boundary_continuous (z v : Pair) : Continuous (boundaryRate f e z v) := by
  have hc : Continuous (fun s => ((mix z s,mix v s),(diff z,diff v))) := by unfold mix; fun_prop
  have ht := (rate_cont f he).comp hc
  unfold boundaryRate
  simpa only [Function.comp_def] using ht

theorem density_continuous (z v : Pair) : Continuous (density f e z v) := by
  have heq : density f e z v = changeRate f e z v - boundaryRate f e z v :=
    funext fun _ => (curl _ _ _ _ _ _).symm
  rw [heq]
  exact (change_continuous f he _ _).sub (boundary_continuous f he _ _)

theorem boundary_zero (z v : Pair) (ha : form f e z.1 v.1 = 0) (hb : form f e z.2 v.2 = 0) :
    (∫ s in (0:ℝ)..1, boundaryRate f e z v s) = 0 := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => form f e (mix z s) (mix v s))
    (fun s _ => form_deriv f he (deriv_mix z s) (deriv_mix v s))
    ((boundary_continuous f he z v).intervalIntegrable 0 1 (μ := volume))
  simpa [boundaryRate,mix,diff,ha,hb] using hh

theorem variation {γ : ℝ → Pair} {v : Pair} (hg : HasDerivAt γ v 0)
    (ha : form f e (γ 0).1 v.1 = 0) (hb : form f e (γ 0).2 v.2 = 0) :
    HasDerivAt (flux f e ∘ γ) (∫ s in (0:ℝ)..1, density f e (γ 0) v s) 0 := by
  have hh : ∀ s, HasDerivAt (fun t => integrand f e (γ t) s) (changeRate f e (γ 0) v s) 0 := by
    intro s
    have hx : HasDerivAt (fun t => (γ t).1) v.1 0 := by simpa using hg.hasFDerivAt.fst.hasDerivAt
    have hy : HasDerivAt (fun t => (γ t).2) v.2 0 := by simpa using hg.hasFDerivAt.snd.hasDerivAt
    exact form_deriv f he (hx.add ((hy.sub hx).const_smul s)) (hy.sub hx)
  have heq : density f e (γ 0) v = changeRate f e (γ 0) v - boundaryRate f e (γ 0) v :=
    funext fun _ => (curl _ _ _ _ _ _).symm
  simp only [heq,Pi.sub_apply]
  rw [intervalIntegral.integral_sub ((change_continuous f he _ _).intervalIntegrable _ _)
    ((boundary_continuous f he _ _).intervalIntegrable _ _),boundary_zero f he _ _ ha hb,sub_zero]
  exact integral_deriv (integrand_smooth f he) hg hh

end TwoMolecules
end PositiveCycles
