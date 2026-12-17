/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two decreasing positive roots force a strict coefficient inequality -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def Falling (a b c d t : ℝ) : Prop :=
  a-b*t+c*t^2-d*t^3 = 0 ∧ -b+2*c*t-3*d*t^2 < 0

theorem cubic_obstruction {a b c d r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r < s) (h₁ : Falling a b c d r) (h₂ : Falling a b c d s) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 9*a*d < b*c := by
  let u := c-d*(r+s)
  have hc : c = u+d*(r+s) := by unfold u; ring
  have hb : b = u*(r+s)+d*r*s := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hrs.ne)
    unfold u
    linear_combination h₂.1 - h₁.1
  have ha : a = u*r*s := by
    have h := h₁.1
    rw [hc,hb] at h
    linear_combination h
  have hl : 0 < u-d*r := by
    have h := h₁.2
    rw [hc,hb] at h
    apply pos_of_mul_pos_right _ (sub_pos.mpr hrs).le
    linarith
  have hh : 0 < d*s-u := by
    have h := h₂.2
    rw [hc,hb] at h
    apply pos_of_mul_pos_right _ (sub_pos.mpr hrs).le
    linarith
  have hd : 0 < d := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr hrs).le
    linarith
  have hu : 0 < u := by linarith [mul_pos hd hr]
  rw [ha,hb,hc]
  refine ⟨by positivity,by positivity,by positivity,hd,?_⟩
  have gap : 0 < r*(d*s-u)^2 + s*(u-d*r)^2 + u*d*(r-s)^2 := by positivity
  linarith

end PositiveCycles.Examples
