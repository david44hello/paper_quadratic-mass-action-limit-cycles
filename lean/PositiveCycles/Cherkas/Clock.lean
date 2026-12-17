/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Definitions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! # A strictly increasing time change along a periodic trajectory -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

open MeasureTheory

theorem shift_surjective {F : ℝ → ℝ} {T S : ℝ} (hc : Continuous F) (hS : 0 < S)
    (h : ∀ t, F (t + T) = F t + S) : Function.Surjective F := by
  have hh (n : ℕ) (t : ℝ) : F (t+n*T) = F t + n*S := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,h,ih,add_mul,one_mul,add_assoc]
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt (|x-F 0| / S)
  have hb := abs_lt.mp ((div_lt_iff₀ hS).mp hn)
  have ha := hh n (-(n*T))
  rw [neg_add_cancel] at ha
  exact intermediate_value_univ (-(n*T)) (0+n*T) hc
    (show x ∈ Icc _ _ from ⟨by linarith [hb.1],by rw [hh]; linarith [hb.2]⟩)

theorem time_change {T : ℝ} {w : ℝ → ℝ} (ht : 0 < T) (hc : Continuous w)
    (hp : ∀ t, 0 < w t) (hw : Function.Periodic w T) :
    ∃ S > (0:ℝ), ∃ e : ℝ ≃o ℝ, ∀ t, e (t+S) = e t + T ∧ HasDerivAt e (w (e t)) t := by
  let F (t : ℝ) := ∫ s in (0:ℝ)..t, (w s)⁻¹
  have hv : Continuous (fun t => (w t)⁻¹) := hc.inv₀ (fun t => (hp t).ne')
  have hd (t : ℝ) : HasDerivAt F (w t)⁻¹ t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  have hm : StrictMono F := strictMono_of_deriv_pos fun t =>
    (hd t).deriv.symm ▸ inv_pos.mpr (hp t)
  let S := F T - F 0
  have hs : 0 < S := sub_pos.mpr (hm ht)
  have hsub (t : ℝ) : HasDerivAt (fun r => F (r+T)-F r) 0 t := by
    have hu := ((hd (t+T)).comp_add_const t T).sub (hd t)
    rw [hw t,sub_self] at hu
    exact hu
  have he (t : ℝ) : F (t+T) = F t + S := by
    have hx := is_const_of_deriv_eq_zero (fun r => (hsub r).differentiableAt)
      (fun r => (hsub r).deriv) t 0
    change F (t+T)-F t = F (0+T)-F 0 at hx
    rw [zero_add] at hx
    unfold S
    linarith
  have ho := shift_surjective (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt) hs he
  let e := hm.orderIsoOfSurjective F ho
  refine ⟨S,hs,e.symm,fun t => ⟨?_,?_⟩⟩
  · apply e.injective
    rw [e.apply_symm_apply]
    exact (congrArg (· + S) (e.apply_symm_apply t).symm).trans (he (e.symm t)).symm
  · have hi := (hd (e.symm t)).of_local_left_inverse e.symm.continuous.continuousAt
      (inv_ne_zero (hp _).ne') (Eventually.of_forall fun u => e.apply_symm_apply u)
    rwa [inv_inv] at hi

end Cherkas
end PositiveCycles
