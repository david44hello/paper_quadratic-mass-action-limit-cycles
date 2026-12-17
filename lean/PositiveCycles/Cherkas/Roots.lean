/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Restoring and trace zeros on the two branches -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

variable {f : Field} {p q : Point} {a x : ℝ}

theorem first_eq (h : Plane.Canonical f p q) (z : Point) :
    (f.eval z).1 = 1+z.1*z.2 := by simp [Field.eval,h.first,Quad.eval]

theorem hyperbola (h : Plane.Canonical f p q) {z : Point} (he : Equilibrium f z) :
    z.1 ≠ 0 ∧ z.2 = -1/z.1 := by
  have hz : 1+z.1*z.2 = 0 := (first_eq h z).symm.trans (congrArg Prod.fst he)
  have hn : z.1 ≠ 0 := by intro hh; simp [hh] at hz
  exact ⟨hn,(eq_div_iff hn).mpr (by linarith)⟩

theorem W2_trace (h : Plane.Canonical f p q) {z : Point} (he : Equilibrium f z) :
    W2 f z.1 = -z.1*f.trace z := by
  obtain ⟨hn,hy⟩ := hyperbola h he
  simp only [W2,Field.trace,Quad.dx,Quad.dy,h.first,hy]
  field_simp
  ring

theorem W4_eq (f : Field) (hx : x ≠ 0) :
    W4 f x = -x^2*f.Q.eval (x,-1/x) := by
  simp only [W4,Quad.eval]
  field_simp
  ring

theorem W4_zero (h : Plane.Canonical f p q) (hx : x ≠ 0) :
    W4 f x = 0 ↔ x = p.1 ∨ x = q.1 := by
  rw [W4_eq f hx,mul_eq_zero,or_iff_right (neg_ne_zero.mpr (pow_ne_zero 2 hx))]
  constructor
  · intro he
    have hz : Equilibrium f (x,-1/x) := by
      apply Prod.ext
      · rw [first_eq h]
        change 1+x*(-1/x) = 0
        field_simp
        ring
      · exact he
    exact (h.only _ hz).imp (congrArg Prod.fst) (congrArg Prod.fst)
  · rintro (rfl'|rfl')
    · rw [rfl',← (hyperbola h h.left).2,Prod.mk.eta]
      exact congrArg Prod.snd h.left
    · rw [rfl',← (hyperbola h h.right).2,Prod.mk.eta]
      exact congrArg Prod.snd h.right

theorem focus_ne (h : Plane.Canonical f p q) (ha : a = p.1 ∨ a = q.1) : a ≠ 0 :=
  ha.elim (fun he => he.symm ▸ h.ordered.1.ne) (fun he => he.symm ▸ h.ordered.2.ne')

theorem only_root (h : Plane.Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hx : 0 < a*x) (hw : W4 f x = 0) : x = a := by
  have hh := (W4_zero h (right_ne_zero_of_mul hx.ne')).mp hw
  have hl := mul_neg_of_neg_of_pos h.ordered.1 h.ordered.2
  rcases ha with rfl|rfl <;> rcases hh with rfl|rfl <;> first | rfl | linarith

theorem damp_ne (h : Regular f p q) (ha : a = p.1 ∨ a = q.1) : damp f a ≠ 0 := by
  have hn := focus_ne h.1 ha
  have hw : W2 f a ≠ 0 := by
    rcases ha with rfl|rfl
    · rw [W2_trace h.1 h.1.left]
      exact mul_ne_zero (neg_ne_zero.mpr hn) h.2.2.1
    · rw [W2_trace h.1 h.1.right]
      exact mul_ne_zero (neg_ne_zero.mpr hn) h.2.2.2
  exact div_ne_zero (mul_ne_zero hw (H_pos f hn).ne') hn

end Cherkas
end PositiveCycles
