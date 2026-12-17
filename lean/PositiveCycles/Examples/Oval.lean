/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.PolarSmooth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regular simple closed energy levels -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set
open scoped ContDiff

namespace Oval

def path (r : ℝ → ℝ) (t : ℝ) := r t • dir t

variable {r : ℝ → ℝ} {L : ℝ}

theorem path_regular (hr : ∀ t, 0 < r t) (hd : ContDiff ℝ ∞ r) (t : ℝ) :
    deriv (path r) t ≠ 0 := by
  have hh := (hd.differentiable (by simp) t).hasDerivAt
  have he := (hh.mul (Real.hasDerivAt_cos t)).prodMk (hh.mul (Real.hasDerivAt_sin t))
  have heq : deriv (path r) t =
      (deriv r t * Real.cos t + r t * -Real.sin t,
       deriv r t * Real.sin t + r t * Real.cos t) := he.deriv
  rw [heq]
  intro hz
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  simp only [Prod.fst_zero,Prod.snd_zero] at hx hy
  apply (hr t).ne'
  linear_combination -Real.sin t*hx + Real.cos t*hy - r t*(Real.sin_sq_add_cos_sq t)

theorem path_inj (hr : ∀ t, 0 < r t) : InjOn (path r) (Ico 0 (2*Real.pi)) := by
  have hnorm (t : ℝ) : (path r t).1^2+(path r t).2^2 = r t^2 := by
    simp only [path,dir,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (r t)^2 * Real.sin_sq_add_cos_sq t
  intro t ht u hu he
  have heq := hnorm t
  rw [he,hnorm] at heq
  have he' := (sq_eq_sq₀ (hr u).le (hr t).le).mp heq
  unfold path at he
  rw [he'] at he
  have hh := smul_right_injective Point (hr t).ne' he
  have ha := Real.Angle.cos_sin_inj (θ := t) (ψ := u) (congrArg Prod.fst hh) (congrArg Prod.snd hh)
  let _ : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0:ℝ)) (p := 2*Real.pi)
    (x := t) (y := u) (by simpa using ht) (by simpa using hu)).mp ha

theorem path_periodic (hl : μ/32 ≤ L) (hu : L ≤ μ/16)
    (hr : ∀ t, 0 < r t ∧ r t • dir t ∈ level L) :
    Function.Periodic (path r) (2*Real.pi) := by
  intro t
  have he : dir (t+2*Real.pi) = dir t := by simp [dir]
  have hs := hr (t+2*Real.pi)
  rw [he] at hs
  rw [path,path,he,(level_ray hl hu _ (dir_ne t)).unique hs (hr t)]

theorem path_range (hl : μ/32 ≤ L) (hu : L ≤ μ/16)
    (hr : ∀ t, 0 < r t ∧ r t • dir t ∈ level L) : range (path r) = level L := by
  refine Subset.antisymm (range_subset_iff.mpr (fun t => (hr t).2)) ?_
  intro z hz
  let w : ℂ := ⟨z.1,z.2⟩
  have hw : w ≠ 0 := by
    intro h
    have hx : z.1 = 0 := congrArg Complex.re h
    have hy : z.2 = 0 := congrArg Complex.im h
    have he := hz.1
    simp [energy,rSq,hx,hy] at he
    linarith [mu_pos]
  have he : ‖w‖ • dir w.arg = z :=
    Prod.ext (Complex.norm_mul_cos_arg w) (Complex.norm_mul_sin_arg w)
  have heq := (level_ray hl hu _ (dir_ne w.arg)).unique (hr w.arg)
    (show 0 < ‖w‖ ∧ ‖w‖ • dir w.arg ∈ level L from ⟨norm_pos_iff.mpr hw,he.symm ▸ hz⟩)
  exact ⟨w.arg,by rw [path,heq,he]⟩

end Oval

theorem level_curve {L : ℝ} (hl : μ/32 ≤ L) (hu : L ≤ μ/16) :
    ∃ γ : ℝ → Point, ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧
      Function.Periodic γ (2*Real.pi) ∧ InjOn γ (Ico 0 (2*Real.pi)) ∧ range γ = level L := by
  choose r hr using fun t => (level_ray hl hu _ (Oval.dir_ne t)).exists
  have hd := Oval.smooth_radius hl hu hr
  have hp := fun t => (hr t).1
  refine ⟨Oval.path r,?_,Oval.path_regular hp hd,Oval.path_periodic hl hu hr,
    Oval.path_inj hp,Oval.path_range hl hu hr⟩
  unfold Oval.path Oval.dir
  fun_prop

end PositiveCycles.Examples
