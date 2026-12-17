/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Leading
public import PositiveCycles.Plane.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The pure quadratic coefficients in the second equation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

theorem top_of_difference {p q r : Quad} {v w a : Point} {b c : ℝ}
    (h : ∀ t : ℝ, q.eval (w+t • a) - b*p.eval (w+t • a) = c*r.eval (0+t • v)) :
    q.top a - b*p.top a = c*r.top v := by
  simp only [Quad.along] at h
  linear_combination (h 1 + h (-1) - 2 * h 0) / 2

namespace Selected

variable {m : Form} {u : ℝ} (s : Selected m u)

theorem top_eq (v : Point) :
    s.system.Q.top (s.L v) - (R m u * scaleX m u)*s.system.P.top (s.L v) =
      K m u * m.field.P.top v := by
  apply top_of_difference (w := origin m u)
  intro t
  let z := t • v
  have hz : origin m u + t • s.L v = s.map z := by rw [← map_smul]; rfl
  rw [hz,zero_add]
  change (s.system.eval (s.map z)).2 - (R m u * scaleX m u) * (s.system.eval (s.map z)).1 =
    K m u * (m.field.eval z).1
  rw [s.eval_eq]
  change K m u * _ + R m u * _ - R m u * scaleX m u * (_ / scaleX m u) = _
  rw [mul_assoc (R m u) (scaleX m u),mul_div_cancel₀ _ s.scale_ne,add_sub_cancel_right]

theorem yy : s.system.Q.yy ∈ Ioo (0:ℝ) 1 := by
  have h := s.top_eq (1,u)
  have he : s.L (1,u) = (0,K m u) := by ext <;> simp [L,basis]
  rw [he,s.first] at h
  have eq : s.system.Q.yy * (K m u)^2 = K m u * m.J u := by
    simpa [Quad.top,Form.field,Form.J] using h
  have hr : s.system.Q.yy = m.J u / K m u := by
    apply (eq_div_iff s.regular).mpr
    apply mul_left_cancel₀ s.regular
    linarith only [eq]
  rw [hr]
  exact s.fraction

theorem xx : s.system.Q.xx < 0 := by
  let v := (-R m u,K m u - u*R m u)
  have he : s.L v = (K m u / scaleX m u,0) := by
    ext <;> simp [L,basis,v]
    ring
  have ht : m.field.P.top v = m.J u * (R m u)^2 - denom m.field * K m u := by
    have hc := coupling m u
    simp only [Form.field] at hc
    simp only [v,Quad.top,Form.field,Form.J]
    linear_combination -K m u * hc
  have h := s.top_eq v
  rw [he,s.first,ht] at h
  have hneg := h.trans_lt s.leading_sign
  simp [Quad.top] at hneg
  exact neg_of_mul_neg_left hneg (sq_nonneg _)

end Selected

end Plane
end PositiveCycles
