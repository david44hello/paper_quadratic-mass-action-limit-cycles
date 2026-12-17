/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Cross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Choosing a direction at infinity from the two isoclines -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

variable {m : Form}

theorem slope_identity (d : Axial m.field) (u : ℝ) :
    m.a02 * m.B u = (u - m.b02/m.a02) * (m.a02 * m.J u) +
      denom m.field * (u - gradient m.field) := by
  have ha : m.a02 ≠ 0 := d.normal
  have hh := d.positive.ne'
  rw [gradient,mul_sub, mul_div_cancel₀ _ hh]
  simp only [denom,Form.field,Form.B,Form.J]
  field_simp
  ring

theorem direction (d : Axial m.field) (hl : lead m.field * m.field.P.yy < 0)
    (ht : m.field.Q.yy ≠ gradient m.field * m.field.P.yy) :
    ∃ u, m.B u = 0 ∧ m.a02 * m.J u < 0 ∧ 0 ≤ m.a02 * m.B' u := by
  let h := gradient m.field
  let r := m.b02/m.a02
  have ha : m.a02 ≠ 0 := d.normal
  have hr : r ≠ h := fun he => ht ((div_eq_iff ha).mp he)
  have hh : m.a02 * m.J h < 0 := by rw [mul_comm]; exact hl
  obtain ⟨t,ht',h₁,h₂⟩ := positive_ends hh
  have hd (u : ℝ) : HasDerivAt (fun x => m.a02 * m.B x) (m.a02 * m.B' u) u :=
    (m.deriv_B u).const_mul _
  have center : m.a02 * m.B h = (h-r) * (m.a02 * m.J h) := by
    rw [slope_identity d,show gradient m.field = h from rfl,sub_self,mul_zero,add_zero]
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have he : m.a02 * m.B h < 0 := center.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hh)
    have ho : 0 < m.a02 * m.B (h+t) := by
      rw [slope_identity d]
      exact add_pos (mul_pos (sub_pos.mpr (hlt.trans (lt_add_of_pos_right _ ht'))) h₂)
        (mul_pos d.positive (sub_pos.mpr (lt_add_of_pos_right h ht')))
    obtain ⟨u,hu,hz,hp⟩ := rising hd (lt_add_of_pos_right h ht') he ho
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
    obtain ⟨u,hu,hz,hp⟩ := rising hd (sub_lt_self h ht') ho he
    refine ⟨u,(mul_eq_zero.mp hz).resolve_left ha,?_,hp⟩
    by_contra! hnn
    have hneg : m.a02 * m.B u < 0 := by
      rw [slope_identity d]
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hu.2.trans hgt).le) hnn)
        (mul_neg_of_pos_of_neg d.positive (sub_neg.mpr hu.2))
    exact hneg.ne hz

end Plane
end PositiveCycles
