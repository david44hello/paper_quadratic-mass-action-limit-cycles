/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.SpinCritical
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Differentiate a continuous logarithm lift along one counterclockwise turn -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Spin
open Set Filter Topology Plane Focal Real

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

open Slices Coverage

theorem local_log {u g : ℝ → ℂ} {b : ℂ} (hu : HasDerivAt u b t)
    (hg : ContinuousAt g t) (he : ∀ᶠ s in 𝓝 t, Complex.exp (g s) = u s) :
    HasDerivAt g (b / u t) t := by
  have hn : u t ≠ 0 := he.self_of_nhds.symm.trans_ne (Complex.exp_ne_zero _)
  have hd := (hu.div_const (u t)).clog_real (by simp [hn])
  rw [div_self hn, div_one] at hd
  apply (hd.add_const (g t)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun s => (g s - g t).im) t :=
    Complex.continuous_im.continuousAt.comp (hg.sub continuousAt_const)
  have hh : (g t - g t).im ∈ Ioo (-π) π := by simp [Real.pi_pos]
  filter_upwards [he, hc.eventually (isOpen_Ioo.mem_nhds hh)] with s hs hl
  rw [← hs,← he.self_of_nhds,← Complex.exp_sub,Complex.log_exp hl.1 hl.2.le,sub_add_cancel]

theorem plane_diff (hd : HasDerivAt γ v t) :
    HasDerivAt (fun s => plane (γ s)) (plane v) t := by
  have he : plane = fun w : Point => (w.1:ℂ) + (w.2:ℂ) * Complex.I := by
    funext w
    apply Complex.ext <;> simp [plane]
  rw [he]
  exact (Examples.vel_fst hd).ofReal_comp.add
    ((Examples.vel_snd hd).ofReal_comp.mul_const Complex.I)

theorem lift_diff {g : ℝ → ℂ} (hd : HasDerivAt γ v t)
    (hg : ContinuousAt g t) (he : ∀ᶠ s in 𝓝 t, Complex.exp (g s) = plane (γ s-z)) :
    HasDerivAt (fun s => (g s).im) (cross (γ t-z) v / radiusSq (γ t-z)) t := by
  have hh := local_log (plane_diff (hd.sub_const z)) hg he
  have hx (x : Point) : (plane v / plane x).im = cross x v / radiusSq x := by
    rw [Complex.div_im, ← sub_div]
    simp only [plane,cross,radiusSq,Complex.normSq_apply]
    ring
  rw [← hx]
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hh

theorem one_rate (ho : Oriented f C z γ T) :
    ∃ y ∈ C, |rate f z y| * T = 2 * π := by
  obtain ⟨ht,_,hc,_,⟨σ,hs,hd⟩,g,hg,he,hh⟩ := ho
  have hder (t : ℝ) (hv : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => (g s).im) (σ * rate f z (γ t)) t := by
    have hn := Icc_mem_nhds hv.1 hv.2
    have hu := lift_diff (z := z) (hd t).1 (hg.continuousAt hn)
      (eventually_of_mem hn he)
    convert hu using 1
    simp only [rate,cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  obtain ⟨t,ht',hturn⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (Complex.continuous_im.comp_continuousOn hg) hder
  simp only [Function.comp_apply,sub_zero,eq_div_iff ht.ne',hh] at hturn
  have hval : σ * rate f z (γ t) * T = 2*π := by simpa using hturn
  refine ⟨γ t,hc ▸ mem_range_self t,?_⟩
  have hab := congrArg abs hval
  rw [abs_mul,abs_mul,show |σ| = 1 by rcases hs with rfl|rfl <;> simp,
    one_mul,abs_of_pos ht,abs_of_pos two_pi_pos] at hab
  exact hab

end PositiveCycles.Spin
