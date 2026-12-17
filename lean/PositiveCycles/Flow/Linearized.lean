/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.PencilFlow
public import PositiveCycles.Examples.Weight
public import PositiveCycles.Examples.FluxForm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # The variational equation and its scalar determinant -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace Variation

open Examples.Isolation

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {X : Field → Point → ℝ → Point}

theorem eval_deriv (f : Field) {α : ℝ → Point} {w : Point} {s : ℝ}
    (h : HasDerivAt α w s) :
    HasDerivAt (f.eval ∘ α) (jac f (α s) w) s :=
  (quad_deriv f.P h).prodMk (quad_deriv f.Q h)

theorem pencil_deriv (f H : Field) {α : ℝ → Point} {w : Point}
    (h : HasDerivAt α w 0) :
    HasDerivAt (fun s => (pencil f H s).eval (α s)) (jac f (α 0) w + H.eval (α 0)) 0 := by
  simp only [eval_pencil]
  have hd := (eval_deriv f h).add ((hasDerivAt_id' (0:ℝ)).smul (eval_deriv H h))
  simpa only [Pi.add_apply,Pi.smul_apply,Function.comp_apply,one_smul,zero_smul,
    zero_add,add_zero] using! hd

theorem linearized (hx : AnalyticFlowAt f γ T X) (H : Field) (v : Point)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let w := param (arc X f H (γ 0) v)
    HasDerivAt w (jac f (γ t) (w t) + H.eval (γ t)) t := by
  let Y := arc X f H (γ 0) v
  have ha : ContDiffAt ℝ ω Y (0,t) := arc_analytic hx H v ht
  have hc : Continuous (fun s : ℝ => (s,t)) := continuous_id.prodMk continuous_const
  have he : time Y t =ᶠ[𝓝 0] (fun s => (pencil f H s).eval (Y (s,t))) := by
    filter_upwards [(hc.tendsto 0).eventually (ha.eventually (by simp)),arc_solves hx H v]
      with s hs hu
    exact (along_second hs).unique (hu.2 t ht)
  have hd := pencil_deriv f H (along_first ha)
  have h₀ : Y (0,t) = γ t := arc_zero hx H v ht
  rw [h₀] at hd
  exact commute ha (hd.congr_of_eventuallyEq he)

def detVar (f : Field) (γ w : ℝ → Point) (t : ℝ) := cross (f.eval (γ t)) (w t)
def force (f H : Field) (γ : ℝ → Point) (t : ℝ) := cross (f.eval (γ t)) (H.eval (γ t))

theorem det_deriv (h : PeriodicSolution f γ T) {w : ℝ → Point} {t : ℝ} (H : Field)
    (hw : HasDerivAt w (jac f (γ t) (w t) + H.eval (γ t)) t) :
    HasDerivAt (detVar f γ w) (f.trace (γ t) * detVar f γ w t + force f H γ t) t := by
  convert Examples.Flux.cross_deriv (eval_deriv f (h.2.2.1 t)) hw using 1
  · rfl
  simp only [detVar,force,cross,jac,Field.trace,Quad.slope,Function.comp_apply,
    Prod.fst_add,Prod.snd_add]
  ring

end Variation
end PositiveCycles
