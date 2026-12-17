/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.EightRates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The affine conjugacy and positivity of the transformed annuli -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

variable {k : ℝ}

theorem chart_left (hb : B k ≠ 0) : Function.LeftInverse (chartInv k) (chart k) := by
  intro z
  apply Prod.ext
  · simp [chart,chartInv]
  · simp only [chart,chartInv]
    field_simp
    ring

theorem chart_right (hb : B k ≠ 0) : Function.RightInverse (chartInv k) (chart k) := by
  intro z
  apply Prod.ext
  · simp [chart,chartInv]
  · simp only [chart,chartInv]
    field_simp
    ring

theorem chart_deriv (k : ℝ) {z : ℝ → Point} {w : Point} {t : ℝ} (h : HasDerivAt z w t) :
    HasDerivAt (fun t => chart k (z t)) (push k w) t := by
  have hx : HasDerivAt (fun s => (z s).1) w.1 t := by simpa using h.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun s => (z s).2) w.2 t := by simpa using h.hasFDerivAt.snd.hasDerivAt
  have h₁ := hx.sub_const (A k)
  have h₂ := ((h₁.const_mul k).sub ((hx.const_mul 2).sub hy)).div_const (B k)
  have hpush : push k w = (w.1,(k*w.1-(2*w.1-w.2))/B k) := by
    simp only [push]
    congr 2
    ring
  rw [hpush]
  exact h₁.prodMk h₂

theorem chart_direction (k : ℝ) (z w : Point) :
    HasDerivAt (fun t : ℝ => chart k (z + t • w)) (push k w) 0 := by
  apply chart_deriv
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z

theorem mixed_term (hk : k ≠ 0) : 12+2*μ-2*k*(k+6) = -2*k*B k := by
  unfold B
  field_simp
  ring

theorem cancel_linear (k : ℝ) : 12+3*μ-k-(12+2*μ)*A k = B k := by
  have hd : 0 < 12+2*μ := by norm_num [μ]
  rw [A,mul_div_cancel₀ _ hd.ne']
  ring

theorem chart_correction (hk : k ≠ 0) (hb : B k ≠ 0) (z : Point) :
    push k (baseField.eval (chartInv k z)) =
      ((eightField k).P.eval z,(eightField k).Q.eval z + z.1*H k/B k) := by
  apply Prod.ext
  · simp only [baseField,eightField,Field.eval,Quad.eval,chartInv,push]
    ring
  · simp only [baseField,eightField,Field.eval,Quad.eval,chartInv,push,C,U,H]
    field_simp
    linear_combination (k*z.1-B k*z.2)*(cancel_linear k) + (B k*z.1*z.2)*(mixed_term hk)

theorem chart_transport (hk : k ≠ 0) (hb : B k ≠ 0) (h : H k = 0) (z : Point) :
    (eightField k).eval (chart k z) = push k (baseField.eval z) := by
  have ht := chart_correction hk hb (chart k z)
  rw [chart_left hb z,h] at ht
  simpa only [mul_zero,zero_div,add_zero,Field.eval] using ht.symm

theorem chart_positive (hk : 2 < k) (hk' : k < 3) (z : Point) (hz : Annulus z) :
    Positive (chart k z) ∧ Positive (chart k (reflect z)) := by
  obtain ⟨hb,_,ha,_,_,_⟩ := parameter_bounds hk.le hk'.le
  obtain ⟨hx,hy⟩ := annulus_coords hz
  rw [abs_le] at hx hy
  unfold R at hx hy
  have bounds (w : Point) (hw : 1 - 1/2000000 ≤ w.1) (hv : 2*w.1 - w.2 ≤ 1 + 2/2000000) :
      Positive (chart k w) := by
    have hp : 0 < w.1-A k := by linarith
    exact ⟨hp,div_pos (by linarith [mul_lt_mul_of_pos_right hk hp]) hb⟩
  exact ⟨bounds z (by linarith) (by linarith),
    bounds (reflect z) (by simp only [reflect]; linarith) (by simp only [reflect]; linarith)⟩

theorem eight_at_root (hl : 2 < k) (hr : k < 3) (h : H k = 0) : ExactEight k := by
  have hk := root_algebraic hl h
  have hb := (parameter_bounds hl.le hr.le).1.ne'
  exact ⟨⟨hl,hr,h,hk⟩,rfl,(eight_steps k).1,eight_ok hl hr,(eight_steps k).2,
    eight_algebraic hk,eight_field k,chart_left hb,chart_right hb,chart_direction k,
    chart_transport (by linarith) hb h,chart_positive hl hr⟩

theorem eight_exact : ∃ k : ℝ, ExactEight k := by
  obtain ⟨k,hl,hr,h⟩ := root_exists
  exact ⟨k,eight_at_root hl hr h⟩

end PositiveCycles.Examples
