/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Weight
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Differentiating a smooth integral along a moving pair of points -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Flux

open Set Filter Topology MeasureTheory Metric
open scoped Interval

abbrev Pair := Point × Point

/-- A fixed segment parameter ranges from zero to one. -/
theorem integral_deriv {F : Pair → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry F))
    {γ : ℝ → Pair} {v : Pair} (hg : HasDerivAt γ v 0) {d : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt (fun t => F (γ t) s) (d s) 0) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..1, F (γ t) s) (∫ s in (0:ℝ)..1, d s) 0 := by
  let D := fun (z : Pair) (s : ℝ) =>
    fderiv ℝ (Function.uncurry F) (z,s) ∘L ContinuousLinearMap.inl ℝ Pair ℝ
  have hc : Continuous (Function.uncurry D) :=
    (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hv (z : Pair) (s : ℝ) : HasFDerivAt (fun x => F x s) (D z s) z := by
    have h := ((hf.differentiable one_ne_zero (z,s)).hasFDerivAt).comp z
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z s)
    exact h
  have hD (s : ℝ) : D (γ 0) s v = d s :=
    ((hv (γ 0) s).comp_hasDerivAt 0 hg).unique (hd s)
  have hc₁ (z : Pair) : Continuous (F z) := hf.continuous.comp
    (continuous_const.prodMk continuous_id)
  have hc₂ : Continuous (D (γ 0)) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (γ 0) 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  have hi : HasFDerivAt (fun z => ∫ s in (0:ℝ)..1, F z s)
      (∫ s in (0:ℝ)..1, D (γ 0) s) (γ 0) := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := D) (bound := fun _ => M) (closedBall_mem_nhds _ zero_lt_one)
    · exact Eventually.of_forall (fun z => (hc₁ z).aestronglyMeasurable)
    · exact (hc₁ _).intervalIntegrable _ _
    · exact hc₂.aestronglyMeasurable
    · refine Eventually.of_forall fun s hs z hz => hM (z,s) ⟨hz,?_⟩
      rw [uIoc_of_le zero_le_one] at hs
      exact Ioc_subset_Icc_self hs
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun s _ z _ => hv z s
  have ht := hi.comp_hasDerivAt 0 hg
  rw [ContinuousLinearMap.intervalIntegral_apply (hc₂.intervalIntegrable _ _),show
    (fun s => D (γ 0) s v) = d from funext hD] at ht
  exact ht

end Flux

end PositiveCycles.Examples
