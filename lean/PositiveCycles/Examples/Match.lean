/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.FluxGeometry
public import PositiveCycles.Examples.FluxForm
public import PositiveCycles.Examples.PolarSmooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Synchronizing two orbit arcs by their radial direction -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Flux

open Filter Topology Set

variable {x y : Point} {γ η : ℝ → Point} {k : ℝ}

def motion (γ : ℝ → Point) := ∀ t, HasDerivAt γ (baseField.eval (γ t)) t

theorem motion.smooth (hg : motion γ) : ContDiff ℝ 1 γ := by
  have he : deriv γ = baseField.eval ∘ γ := funext fun t => (hg t).deriv
  rw [contDiff_one_iff_deriv,he]
  exact ⟨fun t => (hg t).differentiableAt,
    baseField.smooth.continuous.comp (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt)⟩

def constraint (γ η : ℝ → Point) (u : Point) := align (γ u.1,η u.2)

theorem transverse_of_sign (hy : 0 < cross (baseField.eval y) (y-p)) (he : y-p = k • (x-p)) :
    cross (x-p) (baseField.eval y) ≠ 0 := by
  intro h
  have hh := hy
  rw [he] at hh
  have hz : cross (baseField.eval y) (k • (x-p)) = 0 := by
    simp only [cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h ⊢
    linear_combination -k*h
  exact hh.ne' hz

theorem transverse (hy : y ∈ K) (he : y-p = k • (x-p)) :
    cross (x-p) (baseField.eval y) ≠ 0 :=
  transverse_of_sign (angular_cross hy) he

theorem match_direction_of_sign (hg : motion γ) (hh : motion η)
    (hy : 0 < cross (baseField.eval (η 0)) (η 0-p)) (he : η 0-p = k • (γ 0-p)) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ DifferentiableAt ℝ τ 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), align (γ t,η (τ t)) = align (γ 0,η 0) := by
  have hc : ContDiffAt ℝ 1 (constraint γ η) (0,0) := by
    have h₁ := hg.smooth
    have h₂ := hh.smooth
    unfold constraint align cross
    fun_prop
  have hd : (fderiv ℝ (constraint γ η) (0,0) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    apply Oval.invertible
    have hf := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp (0:ℝ)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) (0:ℝ))
    have hv := cross_deriv (hasDerivAt_const (0:ℝ) (γ 0-p)) ((hh 0).sub_const p)
    have heq := hf.hasDerivAt.unique hv
    rw [heq,show cross 0 (η 0-p) = 0 by simp [cross],zero_add]
    exact transverse_of_sign hy he
  exact ⟨hc.implicitFunction one_ne_zero hd,hc.implicitFunction_apply_self one_ne_zero hd,
    (hc.contDiffAt_implicitFunction one_ne_zero hd).differentiableAt one_ne_zero,
    hc.eventually_apply_implicitFunction one_ne_zero hd⟩

theorem match_direction (hg : motion γ) (hh : motion η)
    (hy : η 0 ∈ K) (he : η 0-p = k • (γ 0-p)) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ DifferentiableAt ℝ τ 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), align (γ t,η (τ t)) = align (γ 0,η 0) :=
  match_direction_of_sign hg hh (angular_cross hy) he

theorem match_speed (hg : motion γ) (hh : motion η)
    (he : η 0-p = k • (γ 0-p)) {τ : ℝ → ℝ} (h₀ : τ 0 = 0) (hd : DifferentiableAt ℝ τ 0)
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), align (γ t,η (τ t)) = align (γ 0,η 0)) :
    cross (deriv τ 0 • baseField.eval (η 0)) (γ 0-p) =
      k * cross (baseField.eval (γ 0)) (γ 0-p) := by
  have hη := (hh (τ 0)).scomp 0 hd.hasDerivAt
  have hv := cross_deriv ((hg 0).sub_const p) (hη.sub_const p)
  have hw : HasDerivAt (fun _ : ℝ => align (γ 0,η 0))
      (cross (baseField.eval (γ 0)) (η (τ 0)-p) +
        cross (γ 0-p) (deriv τ 0 • baseField.eval (η (τ 0)))) 0 :=
    hv.congr_of_eventuallyEq (ha.mono fun _ heq => heq.symm)
  have h := hw.unique (hasDerivAt_const _ _)
  rw [h₀,he] at h
  simp only [cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h ⊢
  linear_combination -h

end Flux

end PositiveCycles.Examples
