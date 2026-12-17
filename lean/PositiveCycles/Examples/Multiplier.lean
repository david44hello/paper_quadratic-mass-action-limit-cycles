/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.OrbitInputs
public import PositiveCycles.Examples.Eleven
public import PositiveCycles.Examples.Energy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! # The trace integral over a periodic solution in the annulus -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open MeasureTheory Set

variable {γ : ℝ → Point} {w : Point} {t T : ℝ}

theorem vel_fst (h : HasDerivAt γ w t) : HasDerivAt (fun s => (γ s).1) w.1 t := by
  simpa using h.hasFDerivAt.fst.hasDerivAt

theorem vel_snd (h : HasDerivAt γ w t) : HasDerivAt (fun s => (γ s).2) w.2 t := by
  simpa using h.hasFDerivAt.snd.hasDerivAt

theorem local_derivatives (h : HasDerivAt γ w t) :
    HasDerivAt (fun s => (toLocal (γ s)).1) w.1 t ∧
    HasDerivAt (fun s => (toLocal (γ s)).2) (2*w.1-w.2) t :=
  ⟨(vel_fst h).sub_const 1,((vel_fst h).const_mul 2).sub (vel_snd h)⟩

theorem local_equations (z : Point) :
    (baseField.eval z).1 = du (toLocal z).1 (toLocal z).2 ∧
    2*(baseField.eval z).1-(baseField.eval z).2 = dv (toLocal z).1 (toLocal z).2 := by
  have he := local_field (toLocal z).1 (toLocal z).2
  rw [Prod.mk.eta,local_left] at he
  rw [he]
  simp

def potential (z : Point) : ℝ := phi (toLocal z).1 (toLocal z).2
def correction (z : Point) : ℝ :=
  (12+72*(toLocal z).1)*du (toLocal z).1 (toLocal z).2 + 6*dv (toLocal z).1 (toLocal z).2

theorem potential_deriv (h : HasDerivAt γ (baseField.eval (γ t)) t) :
    HasDerivAt (potential ∘ γ) (correction (γ t)) t := by
  obtain ⟨hu,hv⟩ := local_derivatives h
  rw [(local_equations _).2] at hv
  rw [(local_equations _).1] at hu
  exact phi_motion hu hv

theorem trace_gap {z : Point} (h : Annulus z) : μ/3 < baseField.trace z - correction z := by
  have he := trace_local (toLocal z).1 (toLocal z).2
  rw [Prod.mk.eta,local_left,phi_direction] at he
  rw [he,correction,add_sub_cancel_right]
  exact divergence_lower _ _ h

theorem multiplier_pos (h : PeriodicSolution baseField γ T) (hc : ∀ t, Annulus (γ t)) :
    0 < logMultiplier baseField γ T := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun s => (h.2.2.1 s).continuousAt
  have ht : Continuous (fun s => baseField.trace (γ s)) := by
    unfold Field.trace Quad.dx Quad.dy
    fun_prop
  have hd : Continuous (fun s => correction (γ s)) := by
    unfold correction toLocal du dv
    fun_prop
  have hi := hd.intervalIntegrable (0:ℝ) T (μ := volume)
  have he : (∫ t in (0:ℝ)..T, correction (γ t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := potential ∘ γ)
      (fun s _ => potential_deriv (h.2.2.1 s)) hi]
    have hh := h.2.1 0
    rw [zero_add] at hh
    simp [hh]
  have hc' := ht.intervalIntegrable (0:ℝ) T (μ := volume)
  have hm := intervalIntegral.integral_mono_on h.1.le
    (intervalIntegrable_const (c := μ/3)) (hc'.sub hi) (fun t _ => (trace_gap (hc t)).le)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
  rw [intervalIntegral.integral_sub hc' hi,he,sub_zero] at hm
  exact (mul_pos h.1 (div_pos mu_pos (by norm_num : (0:ℝ)<3))).trans_le hm

end PositiveCycles.Examples
