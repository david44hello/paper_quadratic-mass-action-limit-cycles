/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.FluxVariation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict sign of the moving flux at aligned endpoints -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Flux

open Set

variable {x y b : Point} {k : ℝ}

theorem transverse_motion (he : y-p = k • (x-p))
    (hv : cross b (x-p) = k * cross (baseField.eval x) (x-p)) (s : ℝ) :
    cross (mix (baseField.eval x,b) s) (diff (x,y)) =
      (k-1)*(1-s+s*k)*cross (baseField.eval x) (x-p) := by
  have hd : diff (x,y) = (k-1) • (x-p) := by
    change y-x = _
    rw [sub_smul,one_smul,← he,sub_sub_sub_cancel_right]
  rw [hd]
  simp only [mix,diff,cross,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hv ⊢
  linear_combination s*(k-1)*hv

theorem signed_integral_of_sign (hx : 0 < cross (baseField.eval x) (x-p))
    (hdiv : ∀ s ∈ Icc 0 1, 0 < divergence (mix (x,y) s)) (hne : x ≠ y)
    (hk : 0 < k) (he : y-p = k • (x-p))
    (hv : cross b (x-p) = k * cross (baseField.eval x) (x-p)) :
    (∫ s in (0:ℝ)..1, density (x,y) (baseField.eval x,b) s) ≠ 0 := by
  have hn : k-1 ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh,one_smul] at he
    exact hne (by simpa using he.symm)
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      0 < (k-1)*density (x,y) (baseField.eval x,b) s := by
    have h₁ := hdiv s hs
    have h₂ : 0 < 1-s+s*k := by
      rcases hs.1.eq_or_lt with h|h
      · rw [← h]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (mul_pos h hk)
    rw [density,transverse_motion he hv]
    convert mul_pos (sq_pos_of_ne_zero hn) (mul_pos h₁ (mul_pos h₂ hx)) using 1
    ring
  have hi := intervalIntegral.integral_pos (show (0:ℝ) < 1 by norm_num)
    (continuous_const.mul (continuous_density (x,y) (baseField.eval x,b)) :
      Continuous (fun s => (k-1)*density (x,y) (baseField.eval x,b) s)).continuousOn
    (fun s hs => (hp s (Ioc_subset_Icc_self hs)).le)
    ⟨0,left_mem_Icc.mpr zero_le_one,hp 0 (left_mem_Icc.mpr zero_le_one)⟩
  simp only [Pi.mul_apply] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  exact (mul_ne_zero_iff.mp hi.ne').2

theorem signed_integral (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y)
    (hk : 0 < k) (he : y-p = k • (x-p))
    (hv : cross b (x-p) = k * cross (baseField.eval x) (x-p)) :
    (∫ s in (0:ℝ)..1, density (x,y) (baseField.eval x,b) s) ≠ 0 :=
  signed_integral_of_sign (angular_cross hx)
    (fun s hs => divergence_pos (radial_segment hx hy hk he s hs)) hne hk he hv

end Flux

end PositiveCycles.Examples
