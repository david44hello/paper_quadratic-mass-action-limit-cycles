/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Jacobian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Distinct off-axis foci have distinct slopes and opposite signed radii -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

namespace Form

variable {m : Form} {u v x y : ℝ}

theorem pos_det {z : Point} (h : Focus m.field z) : 0 < m.field.det z := by
  linarith [sq_nonneg (m.field.trace z),h.2]

theorem different_slopes (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : Focus m.field (x,x*u)) (hq : Focus m.field (y,y*v))
    (hne : (x,x*u) ≠ (y,y*v)) : u ≠ v := by
  rintro rfl
  obtain ⟨hc,ha⟩ := (m.zero_iff u x hx).mp hp.1
  obtain ⟨hc',ha'⟩ := (m.zero_iff u y hy).mp hq.1
  have hxy : x ≠ y := by rintro rfl; exact hne rfl
  have hj : m.J u = 0 :=
    (mul_eq_zero.mp (show (x-y)*m.J u = 0 by linarith)).resolve_left (sub_ne_zero.mpr hxy)
  have hb : m.B u = 0 :=
    (mul_eq_zero.mp (show (x-y)*m.B u = 0 by linarith)).resolve_left (sub_ne_zero.mpr hxy)
  have hd := pos_det hp
  rw [m.det_at_zero hx hp.1,D',hc,ha,hj,hb] at hd
  simp at hd

theorem opposite (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : Focus m.field (x,x*u)) (hq : Focus m.field (y,y*v))
    (hne : (x,x*u) ≠ (y,y*v)) : x*y < 0 := by
  have he := m.quadratic_chord u v
  rw [m.slope_root hy hq.1,m.slope_root hx hp.1,sub_zero,mul_zero] at he
  have hu := different_slopes hx hy hp hq hne
  have hh := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hu.symm)
  have ha := mul_pos (pos_det hp) (pos_det hq)
  rw [m.det_at_zero hx hp.1,m.det_at_zero hy hq.1,eq_neg_of_add_eq_zero_left hh] at ha
  apply neg_of_mul_pos_left _ (neg_nonpos.mpr (sq_nonneg (m.D' u)))
  convert ha using 1
  ring

end Form

end Four
end PositiveCycles
