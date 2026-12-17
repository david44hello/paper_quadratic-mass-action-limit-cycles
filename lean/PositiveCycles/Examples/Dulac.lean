/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.InnerBarrier
public import PositiveCycles.Examples.FluxForm
public import PositiveCycles.Examples.FluxGeometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A positive weighted divergence on longer radial chords -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Strip

open Set

theorem certificate (u v : ℝ) :
    modifiedDiv u v =
      47*u^2 + (23-72*u-3*μ)*v^2 - μ - 13*μ^2 +
      (u-2*μ)^2 + (v+3*μ)^2 + 3*μ*(2*u-v)^2 := by
  have h := divergence_identity u v
  unfold rSq at h
  linarith

theorem large_gap {u v : ℝ} (hu : u < offset) (hr : lower ≤ rSq u v) : 0 < modifiedDiv u v := by
  have h₀ : 0 < 47*u^2 + (23-72*u-3*μ)*v^2 - μ - 13*μ^2 := by
    rcases le_or_gt u (1/20) with h|h
    · have hc : 19 ≤ 23-72*u-3*μ := by unfold μ; linarith
      have hb : 0 < 38*lower - μ - 13*μ^2 := by norm_num [lower,μ]
      rw [rSq] at hr
      linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg v),sq_nonneg u]
    · have hc : 0 ≤ 23-72*u-3*μ := by
        have hh : offset < 13/50 := by norm_num [offset,μ]
        have he := hu.trans hh
        unfold μ
        linarith
      have hh : 1/400 < u^2 := by nlinarith
      have hb : μ + 13*μ^2 < 47/400 := by norm_num [μ]
      linarith [mul_nonneg hc (sq_nonneg v)]
  rw [certificate]
  have hm := mu_pos
  positivity

theorem divergence_extended {z : Point} (hu : (toLocal z).1 < offset) (hr : lower ≤ ρ z) :
    0 < Flux.divergence z := by
  have he := trace_local (toLocal z).1 (toLocal z).2
  rw [Prod.mk.eta,local_left,phi_direction] at he
  rw [Flux.divergence,potentialSlope,(local_equations z).2,(local_equations z).1,he,
    add_sub_cancel_right]
  exact mul_pos (Real.exp_pos _) (large_gap hu hr)

theorem radial_floor {x y : Point} {k : ℝ} (hx : lower ≤ ρ x) (hy : lower ≤ ρ y)
    (hk : 0 < k) (he : y-p = k • (x-p)) {s : ℝ} (hs : s ∈ Icc 0 1) :
    lower ≤ ρ (Flux.mix (x,y) s) := by
  have hr : Flux.mix (x,y) s-p = (1+s*(k-1)) • (x-p) := by
    rw [show y = k • (x-p) + p from sub_eq_iff_eq_add.mp he]
    apply Prod.ext <;> simp only [Flux.mix,Flux.diff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  simp only [ρ,Flux.toLocal_scale he,Flux.toLocal_scale hr,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Oval.rSq_scale] at hy ⊢
  have hp : 0 ≤ ρ x := lower_pos.le.trans hx
  rcases le_total 1 k with h|h
  · have hn : 1 ≤ 1+s*(k-1) := by nlinarith [hs.1]
    exact hx.trans (le_mul_of_one_le_left hp (one_le_pow₀ hn))
  · have hn : k ≤ 1+s*(k-1) := by nlinarith [hs.2]
    exact hy.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hn 2) hp)

theorem chord_divergence {S T : Orbit} {x y : Point} {k : ℝ}
    (hs : S ∈ Nest baseField p) (ht : T ∈ Nest baseField p) (hx : x ∈ S) (hy : y ∈ T)
    (hk : 0 < k) (he : y-p = k • (x-p)) (s : ℝ) (hu : s ∈ Icc 0 1) :
    0 < Flux.divergence (Flux.mix (x,y) s) := by
  apply divergence_extended _ (radial_floor (lower_bound hs.1.1 hx) (lower_bound ht.1.1 hy) hk he hu)
  have h₁ := u_lt hs hx
  have h₂ := u_lt ht hy
  simp only [toLocal,Flux.mix,Flux.diff,Prod.fst_add,Prod.fst_sub,Prod.smul_fst,smul_eq_mul] at h₁ h₂ ⊢
  rcases le_total x.1 y.1 with h|h <;> nlinarith [hu.1,hu.2]

end Strip

end PositiveCycles.Examples
