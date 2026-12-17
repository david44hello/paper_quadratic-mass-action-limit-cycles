/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Polynomial
public import PositiveCycles.Flow.Arc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-! # Recovering signed-time solutions from the integral equation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

theorem initial_at_zero (G : Field) (x : Point) :
    ExistsAt G x 0 ∧ flow G x 0 = x := by
  let γ := fun t : ℝ => x + t • G.eval x
  have he : γ 0 = x := by simp [γ]
  have ha : Arc G x 0 γ := by
    refine ⟨he,fun t ht => ?_⟩
    have h : t = 0 := by simpa using ht
    subst t
    rw [he]
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (G.eval x)).const_add x
  exact ⟨⟨γ,ha⟩,ha.value.trans he⟩

variable {c : Coords} {x : Point} {h : ℝ} {X : Paths}

theorem fixed (he : equation ((c,x,h),X) = 0) : X = start x + h • rhs c X := by
  change X - start x - h • rhs c X = 0 at he
  rw [← sub_add_eq_sub_sub] at he
  exact sub_eq_zero.mp he

theorem atTime_zero (he : equation ((c,x,h),X) = 0) : atTime X 0 = x := by
  have hp (v : ScalarPath) : read (primitive v) 0 = 0 := by
    rw [primitive_apply v (show (0:ℝ) ∈ I from ⟨by norm_num,by norm_num⟩)]
    simp
  have hs (z : ℝ) (Y : ScalarPath) : read (constant z + h • primitive Y) 0 = z := by
    change z + h * read (primitive Y) 0 = z
    rw [hp,mul_zero,add_zero]
  rw [fixed he]
  exact Prod.ext (hs x.1 (polynomial c.1 X)) (hs x.2 (polynomial c.2 X))

theorem scaled_deriv (he : equation ((c,x,h),X) = 0)
    {s : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt (atTime X) (h • (ofCoeffs c).eval (atTime X s)) s := by
  have aux (v : Fin 6 → ℝ) (a : ℝ) :
      HasDerivAt (read (constant a + h • primitive (polynomial v X)))
        (h*(quadOfCoeffs v).eval (atTime X s)) s := by
    rw [← read_poly]
    exact ((primitive_deriv (polynomial v X) hs).const_mul h).const_add a
  have hh := (aux c.1 x.1).prodMk (aux c.2 x.2)
  nth_rw 1 [fixed he]
  exact hh

theorem rescale (he : equation ((c,x,h),X) = 0) :
    ExistsAt (ofCoeffs c) x h ∧ flow (ofCoeffs c) x h = atTime X 1 := by
  by_cases hh : h = 0
  · subst h
    have h₀ := fixed he
    rw [zero_smul,add_zero] at h₀
    rw [h₀]
    exact initial_at_zero _ _
  let γ := fun s : ℝ => atTime X (s/h)
  have ha : Arc (ofCoeffs c) x h γ := by
    refine ⟨by rw [show γ 0 = atTime X (0/h) from rfl,zero_div,atTime_zero he],?_⟩
    intro s hs
    have hs' : s/h ∈ Ioo (-2:ℝ) 2 := by
      rcases lt_or_gt_of_ne hh with hn|hp
      · rw [uIcc_of_ge hn.le] at hs
        exact ⟨(lt_div_iff_of_neg hn).mpr (by linarith [hs.2]),
          (div_lt_iff_of_neg hn).mpr (by linarith [hs.1])⟩
      · rw [uIcc_of_le hp.le] at hs
        exact ⟨(lt_div_iff₀ hp).mpr (by linarith [hs.1]),
          (div_lt_iff₀ hp).mpr (by linarith [hs.2])⟩
    have hd := (scaled_deriv he hs').scomp s ((hasDerivAt_id' s).div_const h)
    rw [one_div,inv_smul_smul₀ hh] at hd
    exact hd
  exact ⟨⟨γ,ha⟩,ha.value.trans (by unfold γ; rw [div_self hh])⟩

end LocalFlow
end PositiveCycles
