/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Damping
public import PositiveCycles.Cherkas.Energy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A nonconstant circuit misses the equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

open Examples Real

variable {f : Field} {p q : Point} {a x T : ℝ}

theorem segment_side (hx : 0 < a*x) {t : ℝ} (ht : t ∈ Set.uIcc a x) : 0 < a*t := by
  rw [mem_uIcc] at ht
  rcases mul_pos_iff.mp hx with h|h
  · exact mul_pos h.1 (ht.elim (fun hh => h.1.trans_le hh.1) (fun hh => h.2.trans_le hh.1))
  · exact mul_pos_of_neg_of_neg h.1 (ht.elim (fun hh => hh.2.trans_lt h.2)
      (fun hh => hh.2.trans_lt h.1))

theorem potential_nonneg (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (hx : 0 < a*x) : 0 ≤ potential f a x := by
  obtain ⟨hg,hs⟩ := restoring hf.1 ha
  unfold potential
  rcases le_total a x with h|h
  · apply intervalIntegral.integral_nonneg h
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hh
    · exact hg.ge
    exact (pos_of_mul_pos_right (hs t (segment_side hx (by rwa [uIcc_of_le h])) hh.ne')
      (sub_nonneg.mpr hh.le)).le
  · rw [intervalIntegral.integral_symm,neg_nonneg]
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg h
    intro t ht
    rcases ht.2.eq_or_lt with rfl|hh
    · exact neg_nonneg.mpr hg.le
    exact neg_nonneg.mpr (neg_of_mul_pos_right
      (hs t (segment_side hx (by rwa [uIcc_of_ge h])) hh.ne) (sub_nonpos.mpr hh.le)).le

theorem focus_avoided (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    {z : ℝ → Point} (hT : 0 < T) (hp : Function.Periodic z T)
    (hx : ∀ t, 0 < a*(z t).1)
    (hd : ∀ t, HasDerivAt z ((z t).2,-force f (z t).1 - damp f (z t).1*(z t).2) t)
    (hne : ∃ s t, (z s).1 ≠ (z t).1) (t : ℝ) (ht : (z t).1 = a) : (z t).2 ≠ 0 := by
  have hc := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hk := hp.compact_of_continuous hT.ne' hc
  have hdamp : ContinuousOn (fun y : Point => damp f y.1) (range z) := by
    rintro _ ⟨s,rfl⟩
    exact ((damp_cont f (right_ne_zero_of_mul (hx s).ne')).comp
      continuous_fst.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hdamp
  have hm (s : ℝ) : |damp f (z s).1| ≤ M := by
    simpa [Real.norm_eq_abs] using hM (z s) (mem_range_self _)
  have hm0 := (abs_nonneg _).trans (hm t)
  let A (s : ℝ) := exp (-(2*M)*s)*energy f a (z s)
  have ha' : Antitone A := by
    have hder (s : ℝ) : HasDerivAt A
        (exp (-(2*M)*s)*(-(2*M)*energy f a (z s) - damp f (z s).1*(z s).2^2)) s := by
      convert! (((hasDerivAt_id' s).const_mul (-(2*M))).exp).mul
        (energy_deriv (hx s) (hd s)) using 1
      simp only [Function.comp_apply]
      ring
    apply antitone_of_deriv_nonpos (fun s => (hder s).differentiableAt)
    intro s
    rw [(hder s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    unfold energy
    linarith only [mul_nonneg hm0 (potential_nonneg hf ha (hx s)),
      mul_le_mul_of_nonneg_right (abs_le.mp (hm s)).1 (sq_nonneg (z s).2)]
  intro he
  have hz : A t = 0 := by simp [A,energy,potential,ht,he]
  have hv (s : ℝ) : (z s).2 = 0 := by
    have hmem : z s ∈ z '' Icc t (t+T) := by
      rw [← uIcc_of_le (le_add_of_nonneg_right hT.le),hp.image_uIcc hT.ne' t]
      exact mem_range_self _
    obtain ⟨b,hb,heq⟩ := hmem
    have hh : energy f a (z b) ≤ 0 := nonpos_of_mul_nonpos_right
      ((ha' hb.1).trans_eq hz : A b ≤ 0) (exp_pos _)
    rw [← heq]
    unfold energy at hh
    nlinarith only [hh,potential_nonneg hf ha (hx b)]
  obtain ⟨s,b,hne'⟩ := hne
  exact hne' (is_const_of_deriv_eq_zero (f := fun u => (z u).1)
    (fun r => (vel_fst (hd r)).differentiableAt)
    (fun r => (vel_fst (hd r)).deriv.trans (hv r)) s b)

end Cherkas
end PositiveCycles
