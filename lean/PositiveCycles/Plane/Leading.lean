/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict sign of the second leading coefficient -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

variable {m : Form} {u : ℝ}

theorem shift_product (s : Selected m u) :
    denom m.field * (u - gradient m.field) = R m u * m.J u := by
  have he := slope_identity s.data u
  have ha : m.a02 ≠ 0 := s.data.normal
  rw [s.root,mul_zero,← mul_assoc,sub_mul,div_mul_cancel₀ _ ha] at he
  unfold R
  linarith only [he]

theorem coupling (m : Form) (u : ℝ) :
    R m u * (m.a11+2*m.a02*u) = denom m.field + m.a02 * K m u := by
  simp only [denom,Form.field,K,R,Form.J,Form.B']
  ring

theorem Selected.leading_identity (s : Selected m u) :
    (denom m.field)^2 * lead m.field =
      m.a02 * m.J u * (m.J u * (R m u)^2 - denom m.field * K m u) := by
  let D := denom m.field
  let h := gradient m.field
  let L := m.a11+2*m.a02*u
  have he : lead m.field = m.J u - L*(u-h) + m.a02*(u-h)^2 := by
    simp only [lead,Form.field,L,Form.J,h]
    ring
  have hc : R m u * L = D + m.a02 * K m u := coupling m u
  have hs : D * (u-h) = R m u * m.J u := shift_product s
  calc
    _ = D^2*m.J u - D*L*(D*(u-h)) + m.a02*(D*(u-h))^2 := by rw [he]; unfold D; ring
    _ = D^2*m.J u - D*(R m u*L)*m.J u + m.a02*(R m u*m.J u)^2 := by rw [hs]; ring
    _ = _ := by rw [hc]; unfold D; ring

theorem Selected.leading_sign (s : Selected m u) :
    K m u * (m.J u * (R m u)^2 - denom m.field * K m u) < 0 := by
  have hx := mul_neg_of_pos_of_neg (sq_pos_of_pos s.data.positive) s.lead_neg
  rw [← mul_assoc,s.leading_identity] at hx
  have hy := mul_neg_of_pos_of_neg (neg_pos.mpr s.signed) hx
  have hz : 0 < -(m.a02 * m.J u) * m.a02^2 :=
    mul_pos (neg_pos.mpr s.radial) (sq_pos_of_ne_zero (show m.a02 ≠ 0 from s.data.normal))
  apply neg_of_mul_neg_right _ hz.le
  convert hy using 1
  simp only [Form.field]
  ring

end Plane
end PositiveCycles
