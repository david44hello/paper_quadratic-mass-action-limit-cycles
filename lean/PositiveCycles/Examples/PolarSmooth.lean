/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Radial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Smoothness of the implicitly defined polar radius -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Oval

open Set Filter Topology
open scoped ContDiff

def dir (t : ℝ) : Point := (Real.cos t,Real.sin t)

theorem dir_ne (t : ℝ) : dir t ≠ 0 := by
  intro he
  have hc : Real.cos t = 0 := congrArg Prod.fst he
  have hs : Real.sin t = 0 := congrArg Prod.snd he
  have := Real.sin_sq_add_cos_sq t
  simp [hc,hs] at this

theorem invertible {A : ℝ →L[ℝ] ℝ} (h : A 1 ≠ 0) : A.IsInvertible := by
  have ha (x : ℝ) : A x = x*A 1 := by simpa using A.map_smul x (1:ℝ)
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (A 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · ext
    simp only [ContinuousLinearMap.comp_apply,smul_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul]
    rw [ha]
    field_simp
  · ext
    simp only [ContinuousLinearMap.comp_apply,smul_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul]
    rw [ha]
    field_simp

def polar (x : Point) := radial (dir x.1) x.2

theorem polar_smooth : ContDiff ℝ ∞ polar := by
  unfold polar radial dir energy rSq
  fun_prop

theorem noncritical {t r : ℝ} (hr : 0 < r)
    (hR : rSq (r*(dir t).1) (r*(dir t).2) ≤ R^2) :
    (fderiv ℝ polar (t,r) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
  apply invertible
  have hh := (polar_smooth.differentiable (by simp) (t,r)).hasFDerivAt.comp r
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t r)
  have he := hh.hasDerivAt.unique (radial_deriv (dir t) r)
  rw [he]
  exact (slope_pos (dir_ne t) hr hR).ne'

theorem smooth_radius {L : ℝ} (hl : μ/32 ≤ L) (hu : L ≤ μ/16)
    {r : ℝ → ℝ} (hr : ∀ t, 0 < r t ∧ r t • dir t ∈ level L) : ContDiff ℝ ∞ r := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have h₀ : polar (t,r t) = L := (hr t).2.1
  have hR : rSq (r t*(dir t).1) (r t*(dir t).2) < R^2 := by
    apply lt_of_le_of_ne (hr t).2.2
    intro he
    exact (rim_energy _ _ he).not_ge (h₀.trans_le hu)
  have hc := polar_smooth.contDiffAt (x := (t,r t))
  have hinv := noncritical (t := t) (hr t).1 hR.le
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let ψ := hc.implicitFunction hn hinv
  have hd : ContDiffAt ℝ ∞ ψ t := hc.contDiffAt_implicitFunction hn hinv
  have he : ψ t = r t := hc.implicitFunction_apply_self hn hinv
  have hpos : ∀ᶠ u in 𝓝 t, 0 < ψ u := hd.continuousAt.eventually
    (lt_mem_nhds ((hr t).1.trans_eq he.symm))
  have hb : ContinuousAt (fun u => rSq (ψ u*(dir u).1) (ψ u*(dir u).2)) t := by
    have := hd.continuousAt
    unfold rSq dir
    fun_prop
  have hlt : ∀ᶠ u in 𝓝 t, rSq (ψ u*(dir u).1) (ψ u*(dir u).2) < R^2 :=
    hb.eventually (gt_mem_nhds (by simpa only [he] using hR))
  apply hd.congr_of_eventuallyEq
  filter_upwards [hpos,hlt,hc.eventually_apply_implicitFunction hn hinv] with u h₁ h₂ h₃
  exact (level_ray hl hu _ (dir_ne u)).unique (hr u) ⟨h₁,h₃.trans h₀,h₂.le⟩

end Oval

end PositiveCycles.Examples
