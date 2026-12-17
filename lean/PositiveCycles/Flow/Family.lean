/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Factor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # The forcing integral for arbitrary differentiable coefficient paths -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace Variation

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {X : Field → Point → ℝ → Point}

theorem curve_deriv (h : PeriodicSolution f γ T) (hx : AnalyticFlowAt f γ T X)
    (G : ℝ → Field) (H : Field) (hg : G 0 = f)
    (hd : HasDerivAt (fun s => (G s).coeffs) H.coeffs 0) :
    HasDerivAt (fun s => X (G s) (γ 0) T)
      (fderiv ℝ (flowMap X) (f.coeffs,γ 0,T) (H.coeffs,(0,0))) 0 := by
  have ha := (hx.analytic T (right_mem_Icc.mpr h.1.le)).differentiableAt (by simp)
  let q := fun s => ((G s).coeffs,γ 0,T)
  have hq : HasDerivAt q (H.coeffs,(0,0)) 0 :=
    hd.prodMk ((hasDerivAt_const (0:ℝ) (γ 0)).prodMk (hasDerivAt_const 0 T))
  have hf : HasFDerivAt (flowMap X) (fderiv ℝ (flowMap X) (f.coeffs,γ 0,T)) (q 0) := by
    rw [show q 0 = (f.coeffs,γ 0,T) by simp [q,hg]]
    exact ha.hasFDerivAt
  have he := hf.comp_hasDerivAt 0 hq
  simpa only [Function.comp_def,flowMap,q,ofCoeffs_coeffs] using he

theorem pencil_start (h : PeriodicSolution f γ T) (hx : AnalyticFlowAt f γ T X) (H : Field) :
    ∃ w : Point, cross (f.eval (γ 0)) w =
      Real.exp (logMultiplier f γ T) * (∫ t in (0:ℝ)..T, weighted f H γ t) ∧
      HasDerivAt (fun s => X (pencil f H s) (γ 0) T) w 0 := by
  obtain ⟨w,he,hd⟩ := terminal_formula h hx H 0
  refine ⟨w,?_,?_⟩
  · simpa [cross] using he
  · simpa [SectionPoint] using hd

theorem factor_integral (h : PeriodicSolution f γ T) (H : Field) :
    Real.exp (logMultiplier f γ T) * (∫ t in (0:ℝ)..T, weighted f H γ t) =
      (∫ t in (0:ℝ)..T, Real.exp (∫ r in t..T, f.trace (γ r)) *
        cross (f.eval (γ t)) (H.eval (γ t))) := by
  have hc := Examples.Isolation.continuous_trace h
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t (μ := MeasureTheory.volume))
    (hc.intervalIntegrable t T)
  simp only [weighted,force,logMultiplier,← mul_assoc,← Real.exp_add]
  rw [← hi]
  ring_nf

end Variation

open Variation

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {X : Field → Point → ℝ → Point}

theorem terminal_family (h : PeriodicSolution f γ T) (hx : AnalyticFlowAt f γ T X)
    (G : ℝ → Field) (H : Field) (hg : G 0 = f)
    (hd : HasDerivAt (fun s => (G s).coeffs) H.coeffs 0) :
    ∃ w : Point, cross (f.eval (γ 0)) w =
      (∫ t in (0:ℝ)..T, Real.exp (∫ r in t..T, f.trace (γ r)) *
        cross (f.eval (γ t)) (H.eval (γ t))) ∧
      HasDerivAt (fun s => X (G s) (γ 0) T) w 0 := by
  obtain ⟨w,he,hw⟩ := pencil_start h hx H
  refine ⟨w,he.trans (factor_integral h H),?_⟩
  have hd' : HasDerivAt (fun s => (pencil f H s).coeffs) H.coeffs (0:ℝ) := by
    simp only [coeff_pencil]
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const H.coeffs).const_add f.coeffs
  rw [hw.unique (curve_deriv h hx (pencil f H) H (pencil_zero _ _) hd')]
  exact curve_deriv h hx G H hg hd

end PositiveCycles
