/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.AngleFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A clockwise turn seen in a rotating orthonormal frame -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Turn

open Set

def component (u v l m : ℝ → ℝ) (t : ℝ) :=
  (u t*l t + v t*m t)/Real.sqrt (u t^2+v t^2)

theorem radial_cancel {u v l m a b c : ℝ} (hr : 0 < u^2+v^2)
    (hw : c*(u^2+v^2) = v*a-u*b) :
    (a*l + u*(m*c) + (b*m + v*(-l*c))) * Real.sqrt (u^2+v^2) -
    (u*l+v*m) * ((2*u*a+2*v*b)/(2*Real.sqrt (u^2+v^2))) = 0 := by
  have h := (Real.sqrt_pos.mpr hr).ne'
  rw [sub_eq_zero,← mul_div_assoc,eq_div_iff (mul_ne_zero two_ne_zero h)]
  have hh := Real.sq_sqrt hr.le
  linear_combination 2*(u*m-v*l)*hw + 2*(a*l+u*(m*c)+(b*m+v*(-l*c)))*hh

variable {u v l m θ : ℝ → ℝ} {s t a b c : ℝ}

theorem zero_component (hu : HasDerivAt u a t) (hv : HasDerivAt v b t)
    (hl : HasDerivAt l (m t*c) t) (hm : HasDerivAt m (-l t*c) t)
    (hr : 0 < u t^2+v t^2) (hw : c*(u t^2+v t^2) = v t*a-u t*b) :
    HasDerivAt (component u v l m) 0 t := by
  have hd : HasDerivAt (fun s => u s^2+v s^2) (2*u t*a+2*v t*b) t := by
    simpa using! (hu.pow 2).add (hv.pow 2)
  have he := ((hu.mul hl).add (hv.mul hm)).fun_div (hd.sqrt hr.ne') (Real.sqrt_pos.mpr hr).ne'
  simp only [Pi.add_apply,Pi.mul_apply,radial_cancel (l := l t) (m := m t) hr hw,zero_div] at he
  exact he

theorem fixed_component {g : ℝ → ℝ} (hs : 0 ≤ s)
    (hd : ∀ t ∈ Icc (0:ℝ) s, HasDerivAt g 0 t) : g s = g 0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (f := g)
    (f' := fun _ => 0) (by rw [uIcc_of_le hs]; exact hd) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using he.symm)

theorem full_turn (hs : 0 ≤ s) (hu : 0 < u 0) (hv : v 0 = 0) (h₀ : θ 0 = 0)
    (h₁ : θ s = 2*Real.pi) (hr : ∀ t ∈ Icc (0:ℝ) s, 0 < u t^2+v t^2)
    (hd : ∀ t ∈ Icc (0:ℝ) s, ∃ a b c, HasDerivAt u a t ∧ HasDerivAt v b t ∧
      HasDerivAt θ c t ∧ c*(u t^2+v t^2) = v t*a-u t*b) :
    0 < u s ∧ v s = 0 := by
  have hx := fixed_component (g := component u v (fun t => Real.cos (θ t))
      (fun t => -Real.sin (θ t))) hs (by
    intro t ht
    obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := hd t ht
    exact zero_component h₁ h₂ h₃.cos (by rw [neg_mul]; exact h₃.sin.neg) (hr t ht) h₄)
  have hy := fixed_component (g := component u v (fun t => Real.sin (θ t))
      (fun t => Real.cos (θ t))) hs (by
    intro t ht
    obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := hd t ht
    exact zero_component h₁ h₂ h₃.sin h₃.cos (hr t ht) h₄)
  have hp := Real.sqrt_pos.mpr (hr s (right_mem_Icc.mpr hs))
  simp [component,h₀,h₁,hv,Real.sqrt_sq hu.le,hu.ne'] at hx hy
  exact ⟨by linarith [(div_eq_iff hp.ne').mp hx],hy.resolve_right hp.ne'⟩

end Turn

end PositiveCycles.Examples
