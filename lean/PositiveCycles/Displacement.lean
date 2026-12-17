/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TimeCorrection
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The displacement derivative for a coefficient curve and the return slope -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

namespace Timing
variable {τ : Params → ℝ}

/-- The factor multiplying the derivative is the determinant of the initial
velocity against the horizontal section vector (1,0). -/
theorem family (ht : Timing f γ T τ) (h : PeriodicSolution f γ T)
    (G : ℝ → Field) (H : Field) (hg : G 0 = f)
    (hd : HasDerivAt (fun s => (G s).coeffs) H.coeffs 0) :
    ∃ k, HasDerivAt (fun s => delta (γ 0) τ (G s) 0) k 0 ∧
      k * (-(f.eval (γ 0)).2) =
        (∫ t in (0:ℝ)..T, Real.exp (∫ r in t..T, f.trace (γ r)) *
          cross (f.eval (γ t)) (H.eval (γ t))) := by
  obtain ⟨w,he,hw⟩ := terminal_family h (canonical h) G H hg hd
  obtain ⟨k,hk,hk'⟩ := ht.correction h (a := fun s => ((G s).coeffs,0)) (w := w)
    (by simp [start,hg]) (hd.prodMk (hasDerivAt_const _ _))
    (by simpa only [run,point_zero,ofCoeffs_coeffs] using hw)
  exact ⟨k,by simpa only [delta,sub_zero] using hk, hk'.trans he⟩

theorem variation (ht : Timing f γ T τ) (h : PeriodicSolution f γ T)
    (hn : (f.eval (γ 0)).2 < 0) (H : Field) (hr : Rotates f H (range γ)) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (fun s => delta (γ 0) τ (pencil f H s) 0) k 0 := by
  obtain ⟨w,he,hw⟩ := terminal_rotation h (canonical h) H hr
  have hd : HasDerivAt (fun s => (pencil f H s).coeffs) H.coeffs 0 := by
    simpa only [Variation.coeff_pencil,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const H.coeffs).const_add f.coeffs)
  obtain ⟨k,hk,hk'⟩ := ht.correction h (a := fun s => ((pencil f H s).coeffs,0)) (w := w)
    (by simp [start]) (hd.prodMk (hasDerivAt_const _ _))
    (by simpa only [run,point_zero,ofCoeffs_coeffs] using hw)
  exact ⟨k,pos_of_mul_pos_left (hk'.symm ▸ he) (neg_pos.mpr hn).le,
    by simpa only [delta,sub_zero] using hk⟩

theorem slope_at {P : Params → ℝ} {a : Params} (hp : ContDiffAt ℝ ω P a) :
    HasDerivAt (fun u => P (a.1,u)) (fderiv ℝ P a (0,1)) a.2 := by
  have hd := (hp.differentiableAt (by simp)).hasFDerivAt
  exact hd.comp_hasDerivAt_of_eq a.2 ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2)) rfl

theorem positive_slope (ht : Timing f γ T τ) (h : PeriodicSolution f γ T)
    (hn : (f.eval (γ 0)).2 < 0) :
    ∀ᶠ a in 𝓝 (start f), ContDiffAt ℝ ω (result (γ 0) τ) a ∧
      0 < deriv (fun u => result (γ 0) τ (a.1,u)) a.2 := by
  have hs := ht.result_smooth h
  have he := (slope_at hs).unique (ht.section_derivative h hn)
  have hc : ContinuousAt (fun a => fderiv ℝ (result (γ 0) τ) a (0,1)) (start f) :=
    (hs.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hp : 0 < fderiv ℝ (result (γ 0) τ) (start f) (0,1) := he.symm ▸ Real.exp_pos _
  filter_upwards [hs.eventually (by simp),hc.eventually (lt_mem_nhds hp)] with a ha hpos
  exact ⟨ha,(slope_at ha).deriv.symm ▸ hpos⟩

end Timing
end Section
end PositiveCycles
