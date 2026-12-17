/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Linearized
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Integrating the forced scalar equation over one period -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace Variation

open MeasureTheory Examples.Isolation

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {X : Field → Point → ℝ → Point}

def weighted (f H : Field) (γ : ℝ → Point) (t : ℝ) :=
  Real.exp (-logMultiplier f γ t) * force f H γ t

theorem weighted_continuous (h : PeriodicSolution f γ T) (H : Field) :
    Continuous (weighted f H γ) := by
  have hc : Continuous (logMultiplier f γ) :=
    continuous_iff_continuousAt.mpr fun t => (trace_deriv h t).continuousAt
  have hγ := h.continuous
  unfold weighted force cross Field.eval Quad.eval
  fun_prop

theorem factor_deriv (h : PeriodicSolution f γ T) {w : ℝ → Point} (H : Field) {t : ℝ}
    (hw : HasDerivAt w (jac f (γ t) (w t) + H.eval (γ t)) t) :
    HasDerivAt (fun s => Real.exp (-logMultiplier f γ s) * detVar f γ w s)
      (weighted f H γ t) t := by
  convert (trace_deriv h t).neg.exp.mul (det_deriv h H hw) using 1
  simp only [weighted,Pi.neg_apply]
  ring

theorem solve_det (h : PeriodicSolution f γ T) (H : Field) {w : ℝ → Point}
    (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (jac f (γ t) (w t) + H.eval (γ t)) t) :
    cross (f.eval (γ 0)) (w T) = Real.exp (logMultiplier f γ T) *
      (cross (f.eval (γ 0)) (w 0) + ∫ t in (0:ℝ)..T, weighted f H γ t) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.exp (-logMultiplier f γ s)*detVar f γ w s)
    (fun t ht => factor_deriv h H (hw t (by rwa [uIcc_of_le h.1.le] at ht)))
    ((weighted_continuous h H).intervalIntegrable 0 T (μ := volume))
  have hp : γ T = γ 0 := by simpa using h.2.1 0
  have hz : logMultiplier f γ 0 = 0 := by simp [logMultiplier]
  simp only [detVar,hp,hz,neg_zero,Real.exp_zero,one_mul] at he
  rw [he,add_comm (cross (f.eval (γ 0)) (w 0)),sub_add_cancel,
    Real.exp_neg,mul_inv_cancel_left₀ (Real.exp_ne_zero _)]

/-- Both the coefficient and initial point may vary. Time stays fixed. -/
theorem terminal_formula (h : PeriodicSolution f γ T) (hx : AnalyticFlowAt f γ T X)
    (H : Field) (v : Point) :
    ∃ w : Point, cross (f.eval (γ 0)) w = Real.exp (logMultiplier f γ T) *
        (cross (f.eval (γ 0)) v + ∫ t in (0:ℝ)..T, weighted f H γ t) ∧
      HasDerivAt (fun s => X (pencil f H s) (SectionPoint (γ 0) v s) T) w 0 := by
  have hd := along_first (arc_analytic hx H v (right_mem_Icc.mpr h.1.le))
  refine ⟨_,?_,hd⟩
  have he := solve_det h H (w := param (arc X f H (γ 0) v))
    (fun _ ht => linearized hx H v ht)
  rwa [initial h hx H v] at he

end Variation
end PositiveCycles
