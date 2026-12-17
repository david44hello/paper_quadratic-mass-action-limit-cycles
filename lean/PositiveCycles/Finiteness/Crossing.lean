/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Loaded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A sign-changing angular root is simple or triple -/

@[expose] public section
noncomputable section
namespace PositiveCycles.ExactFrame
open Set Filter Topology Charts Four Plane

variable {f : Field} {p q : Point} {m : Form} {u : ℝ}

def curl (m : Form) (u : ℝ) := m.a11 - m.b02 + 3*m.a02*u

def Crossing (m : Form) (u : ℝ) :=
  0 < m.a02*m.B' u ∨ (m.B' u = 0 ∧ curl m u = 0)

theorem pick_crossing {a b : ℝ} (hn : m.a02 ≠ 0)
    (ha : m.a02*m.B a < 0) (hb : 0 < m.a02*m.B b) (hab : a < b) :
    ∃ u ∈ Ioo a b, m.a02*m.B u = 0 ∧ Crossing m u := by
  obtain ⟨z,hz,he,hp⟩ := rising (fun x => (m.deriv_B x).const_mul m.a02) hab ha hb
  rcases hp.eq_or_lt with hs|hs
  · have hd := (mul_eq_zero.mp hs.symm).resolve_left hn
    let A := fun x => m.a02^2*(x-z)+m.a02*curl m z
    have hf (x : ℝ) : m.a02*m.B x = (x-z)^2*A x := by
      simp only [A,curl,Form.B,Form.J,Form.B'] at he hd ⊢
      linear_combination he + m.a02*(x-z)*hd
    rw [hf] at ha hb
    have hl := neg_of_mul_neg_right ha (sq_nonneg _)
    have hr := pos_of_mul_pos_right hb (sq_nonneg _)
    have hc : Continuous A := by unfold A; fun_prop
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo hab.le hc.continuousOn ⟨hl,hr⟩
    refine ⟨u,hu,by rw [hf,hu',mul_zero],?_⟩
    by_cases hh : u = z
    · subst u
      simp only [A,sub_self,mul_zero,zero_add] at hu'
      exact Or.inr ⟨hd,(mul_eq_zero.mp hu').resolve_left hn⟩
    have eq : m.a02*m.B' u = m.a02^2*(u-z)^2 := by
      simp only [A,curl,Form.B'] at hu' hd ⊢
      linear_combination 2*(u-z)*hu' + m.a02*hd
    exact Or.inl (eq.symm ▸ mul_pos (sq_pos_of_ne_zero hn) (sq_pos_of_ne_zero (sub_ne_zero.mpr hh)))
  exact ⟨z,hz,he,Or.inl hs⟩

theorem crossing_direction (d : Axial m.field) (hl : lead m.field * m.field.P.yy < 0)
    (ht : m.field.Q.yy ≠ gradient m.field * m.field.P.yy) :
    ∃ u, m.B u = 0 ∧ m.a02 * m.J u < 0 ∧ Crossing m u := by
  let h := gradient m.field
  let r := m.b02/m.a02
  have ha : m.a02 ≠ 0 := d.normal
  have hr : r ≠ h := fun he => ht ((div_eq_iff ha).mp he)
  have hh : m.a02 * m.J h < 0 := by rw [mul_comm]; exact hl
  obtain ⟨t,ht',h₁,h₂⟩ := positive_ends hh
  have center : m.a02 * m.B h = (h-r) * (m.a02 * m.J h) := by
    rw [slope_identity d,show gradient m.field = h from rfl,sub_self,mul_zero,add_zero]
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have he : m.a02 * m.B h < 0 := center.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hh)
    have ho : 0 < m.a02 * m.B (h+t) := by
      rw [slope_identity d]
      exact add_pos (mul_pos (sub_pos.mpr (hlt.trans (lt_add_of_pos_right _ ht'))) h₂)
        (mul_pos d.positive (sub_pos.mpr (lt_add_of_pos_right h ht')))
    obtain ⟨u,hu,hz,hp⟩ := pick_crossing ha he ho (lt_add_of_pos_right h ht')
    refine ⟨u,(mul_eq_zero.mp hz).resolve_left ha,?_,hp⟩
    by_contra! hnn
    have hpos : 0 < m.a02 * m.B u := by
      rw [slope_identity d]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hlt.trans hu.1).le) hnn)
        (mul_pos d.positive (sub_pos.mpr hu.1))
    exact hpos.ne' hz
  · have he : 0 < m.a02 * m.B h := center.symm ▸ mul_pos_of_neg_of_neg (sub_neg.mpr hgt) hh
    have ho : m.a02 * m.B (h-t) < 0 := by
      rw [slope_identity d]
      exact add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr ((sub_lt_self _ ht').trans hgt)) h₁)
        (mul_neg_of_pos_of_neg d.positive (sub_neg.mpr (sub_lt_self h ht')))
    obtain ⟨u,hu,hz,hp⟩ := pick_crossing ha ho he (sub_lt_self h ht')
    refine ⟨u,(mul_eq_zero.mp hz).resolve_left ha,?_,hp⟩
    by_contra! hnn
    have hneg : m.a02 * m.B u < 0 := by
      rw [slope_identity d]
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hu.2.trans hgt).le) hnn)
        (mul_neg_of_pos_of_neg d.positive (sub_neg.mpr hu.2))
    exact hneg.ne hz


end PositiveCycles.ExactFrame
