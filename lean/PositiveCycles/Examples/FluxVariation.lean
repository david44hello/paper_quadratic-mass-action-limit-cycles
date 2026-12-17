/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.FluxGeometry
public import PositiveCycles.Examples.FluxForm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # Variation of the weighted flux along a moving radial segment -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Flux

open MeasureTheory Isolation

def integrand (z : Pair) (s : ℝ) := form (mix z s) (diff z)
def flux (z : Pair) := ∫ s in (0:ℝ)..1, integrand z s
def changeRate (z v : Pair) (s : ℝ) := rate (mix z s) (diff z) (mix v s) (diff v)
def boundaryRate (z v : Pair) (s : ℝ) := rate (mix z s) (mix v s) (diff z) (diff v)
def density (z v : Pair) (s : ℝ) := divergence (mix z s) * cross (mix v s) (diff z)

theorem integrand_smooth : ContDiff ℝ 1 (Function.uncurry integrand) := by
  unfold Function.uncurry integrand form potential phi toLocal cross Field.eval Quad.eval mix diff
  fun_prop

theorem continuous_flux : Continuous flux :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) integrand_smooth.continuous 0 1

theorem rate_continuous :
    Continuous (fun p : (Point × Point) × (Point × Point) => rate p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold rate potential phi potentialSlope toLocal cross jac Quad.slope Quad.dx Quad.dy
    Field.eval Quad.eval
  fun_prop

theorem continuous_change (z v : Pair) : Continuous (changeRate z v) := by
  have hc : Continuous (fun s => ((mix z s,diff z),(mix v s,diff v))) := by unfold mix; fun_prop
  exact rate_continuous.comp hc

theorem continuous_boundary (z v : Pair) : Continuous (boundaryRate z v) := by
  have hc : Continuous (fun s => ((mix z s,mix v s),(diff z,diff v))) := by unfold mix; fun_prop
  exact rate_continuous.comp hc

theorem continuous_density (z v : Pair) : Continuous (density z v) := by
  have he : density z v = changeRate z v - boundaryRate z v :=
    funext fun _ => (curl _ _ _ _).symm
  rw [he]
  exact (continuous_change z v).sub (continuous_boundary z v)

theorem deriv_mix (z : Pair) (s : ℝ) : HasDerivAt (mix z) (diff z) s := by
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (diff z)).const_add z.1

theorem boundary_zero (z v : Pair) (ha : form z.1 v.1 = 0) (hb : form z.2 v.2 = 0) :
    (∫ s in (0:ℝ)..1, boundaryRate z v s) = 0 := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => form (mix z s) (mix v s)) (fun s _ => form_deriv (deriv_mix z s) (deriv_mix v s))
    ((continuous_boundary z v).intervalIntegrable 0 1 (μ := volume))
  simpa [boundaryRate,mix,diff,ha,hb] using hh

theorem variation {γ : ℝ → Pair} {v : Pair} (hg : HasDerivAt γ v 0)
    (ha : form (γ 0).1 v.1 = 0) (hb : form (γ 0).2 v.2 = 0) :
    HasDerivAt (flux ∘ γ) (∫ s in (0:ℝ)..1, density (γ 0) v s) 0 := by
  have hh : ∀ s, HasDerivAt (fun t => integrand (γ t) s) (changeRate (γ 0) v s) 0 := by
    intro s
    have hx : HasDerivAt (fun t => (γ t).1) v.1 0 := by simpa using hg.hasFDerivAt.fst.hasDerivAt
    have hy : HasDerivAt (fun t => (γ t).2) v.2 0 := by simpa using hg.hasFDerivAt.snd.hasDerivAt
    exact form_deriv (hx.add ((hy.sub hx).const_smul s)) (hy.sub hx)
  have he : density (γ 0) v = changeRate (γ 0) v - boundaryRate (γ 0) v :=
    funext fun _ => (curl _ _ _ _).symm
  simp only [he,Pi.sub_apply]
  rw [intervalIntegral.integral_sub ((continuous_change _ _).intervalIntegrable _ _)
    ((continuous_boundary _ _).intervalIntegrable _ _),boundary_zero _ _ ha hb,sub_zero]
  exact integral_deriv integrand_smooth hg hh

end Flux

end PositiveCycles.Examples
