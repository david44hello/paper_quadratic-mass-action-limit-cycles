/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Levels.First
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The last level has an outer ray of negativity on a chosen side -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Levels

open Cherkas Balance

variable {f : Field} {p q : Point} {a c x y : ℝ}

theorem cubic_split {F : ℝ → ℝ} {B D E G i j : ℝ}
    (h : ∀ x, F x = B*x^3+D*x^2+E*x+G)
    (hi : i < 0) (hj : 0 < j) (hl : F i = 0) (hr : F j = 0) (h₀ : 0 < F 0) :
    ∃ C : ℝ, C < 0 ∧ ∀ x, F x = (x-i)*(x-j)*(B*x+C) := by
  let U := D+B*i
  let V := E+U*i
  let C := U+B*j
  let Q := fun x => B*x^2+U*x+V
  have h₁ (x : ℝ) : F x = (x-i)*Q x := by
    rw [h]
    rw [h] at hl
    unfold Q V U
    linear_combination hl
  rw [h₁] at hr
  have he := (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr (hi.trans hj).ne')
  have h₂ (x : ℝ) : Q x = (x-j)*(B*x+C) := by
    unfold Q at he ⊢
    unfold C
    linear_combination he
  have h₃ (x : ℝ) : F x = (x-i)*(x-j)*(B*x+C) := by rw [h₁,h₂,mul_assoc]
  refine ⟨C,?_,h₃⟩
  rw [h₃,mul_zero,zero_add] at h₀
  exact neg_of_mul_pos_right h₀ (mul_neg_of_pos_of_neg (sub_pos.mpr hi) (sub_neg.mpr hj)).le

theorem last_form (hf : Regular f p q) (hs : OccupiedSides f) :
    ∃ i j B C : ℝ, i < 0 ∧ 0 < j ∧ C < 0 ∧
      ∀ x, P f (atInfinity f) x = (x-i)*(x-j)*(B*x+C) := by
  let F := P f (atInfinity f)
  obtain ⟨b,d,h⟩ := expansion hf (atInfinity f)
  let B := span f*b
  let D := span f*d
  let E := -f.Q.y*span f^2
  let G := f.Q.yy*span f^2
  have he (x) : F x = B*x^3+D*x^2+E*x+G := by
    unfold F
    rw [P,h]
    unfold B D E G quartic span
    ring
  have hn := span_ne hf hs
  have h₀ : 0 < F 0 := by simpa [he,G] using mul_pos hf.1.power.1 (sq_pos_of_ne_zero hn)
  have hc : Continuous F := by unfold F P level W2 R W4; fun_prop
  obtain ⟨⟨x,hx,h₁⟩,y,hy,h₂⟩ := negative hs hn (atInfinity f)
  obtain ⟨i,hi,hl⟩ := intermediate_value_Ioo hx.le hc.continuousOn
    (show 0 ∈ Ioo (F x) (F 0) from ⟨h₁,h₀⟩)
  obtain ⟨j,hj,hr⟩ := intermediate_value_Ioo' hy.le hc.continuousOn
    (show 0 ∈ Ioo (F y) (F 0) from ⟨h₂,h₀⟩)
  obtain ⟨C,hC,hf'⟩ := cubic_split he hi.2 hj.1 hl hr h₀
  exact ⟨i,j,B,C,hi.2,hj.1,hC,hf'⟩

theorem choose_ray (hf : Regular f p q) (hs : OccupiedSides f) :
    ∃ a, (a = p.1 ∨ a = q.1) ∧ Outward f a := by
  obtain ⟨i,j,B,C,hi,hj,hC,he⟩ := last_form hf hs
  obtain ⟨a,ha,hb⟩ : ∃ a, (a = p.1 ∨ a = q.1) ∧ B*a ≤ 0 := by
    rcases le_total B 0 with h|h
    · exact ⟨q.1,Or.inr rfl,mul_nonpos_of_nonpos_of_nonneg h hf.1.ordered.2.le⟩
    · exact ⟨p.1,Or.inl rfl,mul_nonpos_of_nonneg_of_nonpos h hf.1.ordered.1.le⟩
  have aff {x : ℝ} (hx : 0 < a*x) : B*x+C < 0 := by
    have hbx : B*x ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero (focus_ne hf.1 ha))
      convert mul_nonpos_of_nonpos_of_nonneg hb hx.le using 1
      ring
    exact add_neg_of_nonpos_of_neg hbx hC
  refine ⟨a,ha,?_⟩
  intro x y hx hy hxy hn
  rw [he] at hn ⊢
  have ht := pos_of_mul_neg_left hn (aff hx).le
  apply mul_neg_of_pos_of_neg _ (aff hy)
  rcases (focus_ne hf.1 ha).lt_or_gt with h|h
  · have hx' := neg_of_mul_pos_right hx h.le
    have hu : x < i := sub_neg.mp (neg_of_mul_pos_left ht (sub_neg.mpr (hx'.trans hj)).le)
    have hv : y < x := lt_of_not_ge fun he' => hxy.not_ge (mul_le_mul_of_nonpos_left he' h.le)
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (hv.trans hu)) (sub_neg.mpr (hv.trans (hx'.trans hj)))
  · have hx' := pos_of_mul_pos_right hx h.le
    have hu : j < x := sub_pos.mp (pos_of_mul_pos_right ht (sub_pos.mpr (hi.trans hx')).le)
    have hv := lt_of_mul_lt_mul_left hxy h.le
    exact mul_pos (sub_pos.mpr ((hi.trans hx').trans hv)) (sub_pos.mpr (hu.trans hv))

end Levels
end PositiveCycles
