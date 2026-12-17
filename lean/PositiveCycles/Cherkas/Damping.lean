/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Restoring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single, simple damping zero on each half-line -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

variable {f : Field} {p q : Point} {a : ℝ}

theorem factor_W2 (h : Regular f p q) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ ∀ x, W2 f x = -f.Q.xy*(x-l)*(x-r) := by
  have hb := h.2.1
  have ha : 0 < 1 + 2*f.Q.yy := by linarith [h.1.power.1]
  let D := f.Q.y^2 + 4*f.Q.xy*(1+2*f.Q.yy)
  have hh : |f.Q.y| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  have he : (Real.sqrt D)^2 = D := Real.sq_sqrt (by unfold D; positivity)
  refine ⟨(-f.Q.y-Real.sqrt D)/(2*f.Q.xy),(-f.Q.y+Real.sqrt D)/(2*f.Q.xy),
    div_neg_of_neg_of_pos (by linarith [(abs_lt.mp hh).1]) (by positivity),
    div_pos (by linarith [(abs_lt.mp hh).2]) (by positivity),?_⟩
  intro x
  unfold W2
  field_simp
  unfold D at *
  nlinarith only [he]

theorem damping (h : Regular f p q) (ha : a = p.1 ∨ a = q.1) :
    ∃ b : ℝ, 0 < a*b ∧ b ≠ a ∧ damp f b = 0 ∧
      ∀ x : ℝ, 0 < a*x → x ≠ b → (x-b)*damp f x < 0 := by
  obtain ⟨l,r,hl,hr,he⟩ := factor_W2 h
  have hb := h.2.1
  have hn := damp_ne h ha
  rcases (focus_ne h.1 ha).lt_or_gt with h₁|h₁
  · have hz : damp f l = 0 := by simp [damp,he]
    refine ⟨l,mul_pos_of_neg_of_neg h₁ hl,fun e => hn (e ▸ hz),hz,?_⟩
    intro x hx hne
    have hp := neg_of_mul_pos_right hx h₁.le
    have hu := H_pos f hp.ne
    rw [damp,he,← mul_div_assoc]
    apply div_neg_of_pos_of_neg _ hp
    rw [show (x-l)*(-f.Q.xy*(x-l)*(x-r)*H f x) = f.Q.xy*(x-l)^2*(r-x)*H f x by ring]
    exact mul_pos (mul_pos (mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (sub_pos.mpr (hp.trans hr))) hu
  · have hz : damp f r = 0 := by simp [damp,he]
    refine ⟨r,mul_pos h₁ hr,fun e => hn (e ▸ hz),hz,?_⟩
    intro x hx hne
    have hp := pos_of_mul_pos_right hx h₁.le
    have hu := H_pos f hp.ne'
    rw [damp,he,← mul_div_assoc]
    apply div_neg_of_neg_of_pos _ hp
    rw [show (x-r)*(-f.Q.xy*(x-l)*(x-r)*H f x) = -(f.Q.xy*(x-l)*(x-r)^2*H f x) by ring]
    exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos hb (sub_pos.mpr (hl.trans hp)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hu)

end Cherkas
end PositiveCycles
