/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signs on each side of a restoring zero -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

variable {f : Field} {p q : Point} {a x : ℝ}

theorem inner_sign (h : Plane.Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hx : 0 < a*x) (hl : (x-a)*x < 0) : W4 f x < 0 := by
  have hn := right_ne_zero_of_mul hx.ne'
  have hne : x ≠ a := by intro he; simp [he] at hl
  have hw : W4 f x ≠ 0 := fun he => hne (only_root h ha hx he)
  by_contra! hh
  have hc : Continuous (fun t : ℝ => W4 f (t*x)) := by unfold W4; fun_prop
  have h₀ : W4 f (0*x) < 0 := by simpa [W4] using h.power.1
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show 0 ∈ Ioo (W4 f (0*x)) (W4 f (1*x)) from ⟨h₀,by rw [one_mul]; exact hh.lt_of_ne hw.symm⟩)
  have htx : 0 < a*(t*x) := by rw [mul_left_comm]; exact mul_pos ht.1 hx
  have hi := only_root h ha htx he
  linarith only [hl,congrArg (· * x) hi,mul_pos (sub_pos.mpr ht.2) (sq_pos_of_ne_zero hn)]

def reciprocal (f : Field) (x t : ℝ) :=
  -x^2*(f.Q.c*t^2 + f.Q.x*x*t + f.Q.xx*x^2) +
    x*(f.Q.y*t^3 + f.Q.xy*x*t^2) - f.Q.yy*t^4

theorem reciprocal_eq (f : Field) (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    reciprocal f x t = t^4*W4 f (x/t) := by
  unfold reciprocal W4
  field_simp

theorem outer_sign (h : Plane.Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hx : 0 < a*x) (hl : 0 < (x-a)*x) : 0 < W4 f x := by
  have hn := right_ne_zero_of_mul hx.ne'
  have hne : x ≠ a := by intro he; simp [he] at hl
  have hw : W4 f x ≠ 0 := fun he => hne (only_root h ha hx he)
  by_contra! hh
  have hc : Continuous (reciprocal f x) := by unfold reciprocal; fun_prop
  have h₀ : 0 < reciprocal f x 0 := by
    rw [show reciprocal f x 0 = -f.Q.xx*x^4 by unfold reciprocal; ring]
    exact mul_pos (neg_pos.mpr h.leading) (by positivity)
  have h₁ : reciprocal f x 1 < 0 := by
    rw [reciprocal_eq f x one_ne_zero,one_pow,one_mul,div_one]
    exact hh.lt_of_ne hw
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show 0 ∈ Ioo (reciprocal f x 1) (reciprocal f x 0) from ⟨h₁,h₀⟩)
  rw [reciprocal_eq f x ht.1.ne'] at he
  have htx : 0 < a*(x/t) := by rw [← mul_div_assoc]; exact div_pos hx ht.1
  have hi := (div_eq_iff ht.1.ne').mp
    (only_root h ha htx ((mul_eq_zero.mp he).resolve_left (pow_ne_zero 4 ht.1.ne')))
  linarith only [hl,congrArg (· * x) hi,mul_pos (sub_pos.mpr ht.2) hx]

theorem restoring (h : Plane.Canonical f p q) (ha : a = p.1 ∨ a = q.1) :
    force f a = 0 ∧ ∀ x : ℝ, 0 < a*x → x ≠ a → 0 < (x-a)*force f x := by
  constructor
  · simp [force,(W4_zero h (focus_ne h ha)).mpr ha]
  intro x hx hn
  have h₀ := right_ne_zero_of_mul hx.ne'
  have hp : 0 < (x-a)*x*W4 f x := by
    rcases (mul_ne_zero (sub_ne_zero.mpr hn) h₀).lt_or_gt with h'|h'
    · exact mul_pos_of_neg_of_neg h' (inner_sign h ha hx h')
    · exact mul_pos h' (outer_sign h ha hx h')
  apply pos_of_mul_pos_left _ (sq_nonneg x)
  convert mul_pos hp (sq_pos_of_pos (H_pos f h₀)) using 1
  unfold force
  field_simp

end Cherkas
end PositiveCycles
