/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Compression of the outer branch at positive primitive levels -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

namespace Model
open Lienard

variable (m : Model) {x y z : ℝ}

def scale (x : ℝ) := m.w x * (x-m.b)
def slope (x : ℝ) := m.α+1 + m.b/(x-m.b)
def residual (a x : ℝ) := m.scale x - m.slope a * m.A x

theorem slope_anti (hx : m.b < x) (hxy : x < y) : m.slope y < m.slope x := by
  unfold slope
  exact add_lt_add_right (div_lt_div_of_pos_left m.bpos (sub_pos.mpr hx)
    (sub_lt_sub_right hxy m.b)) _

theorem dresidual (a : ℝ) (hx : m.b < x) :
    HasDerivAt (m.residual a) (m.D x*(m.slope x-m.slope a)) x := by
  have hp := m.bpos.trans hx
  have hn := sub_ne_zero.mpr hx.ne'
  convert! ((m.dw hp).mul ((hasDerivAt_id' x).sub_const m.b)).sub
    ((m.dA hp).const_mul (m.slope a)) using 1
  unfold D slope
  field_simp
  ring

theorem scale_tail (hz : m.b < z) (he : m.A z = 0) (hzx : z < x) (hxy : x < y)
    (ha : 0 < m.A x) : m.scale y * m.A x < m.scale x * m.A y := by
  have hx := hz.trans hzx
  have hd (t) (ht : m.b < t) : 0 < m.D t :=
    div_pos (mul_pos (m.wp _) (sub_pos.mpr ht)) (m.bpos.trans ht)
  have hc : ContinuousOn (m.residual x) (Icc z y) := fun t ht =>
    (m.dresidual x (hz.trans_le ht.1)).continuousAt.continuousWithinAt
  have hl : m.residual x z < m.residual x x := by
    refine rise hzx (hc.mono (Icc_subset_Icc_right hxy.le)) ?_
    intro t ht
    have hp := hz.trans ht.1
    exact ⟨_,mul_pos (hd _ hp) (sub_pos.mpr (m.slope_anti hp ht.2)),m.dresidual x hp⟩
  have hr : m.residual x y < m.residual x x := by
    refine fall hxy (hc.mono (Icc_subset_Icc_left hzx.le)) ?_
    intro t ht
    have hp := hx.trans ht.1
    exact ⟨_,mul_neg_of_pos_of_neg (hd _ hp) (sub_neg.mpr (m.slope_anti hx ht.1)),m.dresidual x hp⟩
  have hA : m.A x < m.A y := by
    refine rise hxy (fun _ ht => (m.dA (m.bpos.trans (hx.trans_le ht.1))).continuousAt.continuousWithinAt) ?_
    exact fun _ ht => ⟨_,hd _ (hx.trans ht.1),m.dA (m.bpos.trans (hx.trans ht.1))⟩
  have hs : 0 < m.residual x x := by
    refine lt_trans ?_ hl
    rw [residual,he,mul_zero,sub_zero]
    exact mul_pos (m.wp z) (sub_pos.mpr hz)
  have hr' := mul_lt_mul_of_pos_right hr ha
  have hs' := mul_lt_mul_of_pos_left hA hs
  unfold residual at hr' hs'
  linarith only [hr',hs']


theorem K_factor (x : ℝ) :
    m.K x = m.scale x * (m.h x/(x-m.b)) * ((x-1)/(x-m.b)) := by
  by_cases he : x = m.b
  · simp [he,K]
  have hh := sub_ne_zero.mpr he
  unfold K scale
  field_simp

theorem tail (hz : m.b < z) (he : m.A z = 0) (hzx : z < x) (hxy : x < y)
    (ha : 0 < m.A x) (hb : 0 < m.A y) (hp : 0 < m.h x) (hq : 0 < m.h y) :
    m.K y / m.A y ≤ m.K x / m.A x := by
  have hx := hz.trans hzx
  have hy := hx.trans hxy
  have hu : m.scale y / m.A y < m.scale x / m.A x :=
    (div_lt_div_iff₀ hb ha).mpr (m.scale_tail hz he hzx hxy ha)
  have hv : m.h y / (y-m.b) < m.h x / (x-m.b) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx),h,h]
    linarith only [mul_pos m.good (sub_pos.mpr hxy)]
  have hw : (y-1)/(y-m.b) < (x-1)/(x-m.b) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx)]
    linarith only [mul_pos (sub_pos.mpr m.beyond) (sub_pos.mpr hxy)]
  have ht := mul_le_mul hu.le hv.le (div_pos hq (sub_pos.mpr hy)).le
    (div_pos (mul_pos (m.wp x) (sub_pos.mpr hx)) ha).le
  have hs := mul_le_mul ht hw.le
    (div_pos (sub_pos.mpr (m.beyond.trans hy)) (sub_pos.mpr hy)).le
    (mul_pos (div_pos (mul_pos (m.wp x) (sub_pos.mpr hx)) ha)
      (div_pos hp (sub_pos.mpr hx))).le
  rw [m.K_factor,m.K_factor]
  simpa only [div_mul_eq_mul_div] using hs

end Model

end InvariantBranch
end PositiveCycles
