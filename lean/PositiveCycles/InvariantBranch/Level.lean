/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One crossing of the force to damping ratios at equal primitive levels -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

namespace Model

variable (m : Model) {x y X Y : ℝ}

def gauge (x y : ℝ) :=
  (m.b + m.α*((m.b-x)-(y-m.b))) / ((m.b-x)*(y-m.b))

def test (x y : ℝ) :=
  -(m.p*(m.b-1))*m.gauge x y - (m.b*m.u + m.α*(m.p+m.u*(m.b-1)))

theorem W_pos (hx : 0 < x) (hl : x < m.b) (hr : m.b < y) (he : m.A x = m.A y) :
    0 < m.W x ∧ 0 < m.W y := by
  have hh := m.level hx (m.bpos.trans hr) he
  have hp : 0 < m.w x * m.W x := by
    rcases le_total 0 m.α with h|h
    · exact mul_pos (m.wp x) (sub_pos.mpr
        ((mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hl.le)).trans_lt m.bpos))
    rw [hh]
    exact mul_pos (m.wp y) (sub_pos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hr.le)).trans_lt m.bpos))
  exact ⟨pos_of_mul_pos_right hp (m.wp x).le,pos_of_mul_pos_right (hp.trans_eq hh) (m.wp y).le⟩

theorem difference (hx : 0 < x) (hl : x < m.b) (hr : m.b < y) (he : m.A x = m.A y) :
    (m.K x - m.K y)*m.W y = m.w x*(y-x)*m.test x y := by
  have hh := m.level hx (m.bpos.trans hr) he
  unfold K
  rw [sub_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,
    show m.w y * m.h y * (y-1) * m.W y = m.w x * m.W x * m.h y * (y-1) by rw [hh]; ring]
  have h₁ := sub_ne_zero.mpr hl.ne
  have h₂ := sub_ne_zero.mpr hr.ne'
  have h₃ := sub_ne_zero.mpr hl.ne'
  unfold test gauge W h
  field_simp
  ring

theorem compare_test (hx : 0 < x) (hl : x < m.b) (hr : m.b < y) (he : m.A x = m.A y) :
    (m.K x < m.K y ↔ m.test x y < 0) ∧ (m.K y < m.K x ↔ 0 < m.test x y) := by
  have hh := (m.W_pos hx hl hr he).2
  have hp := mul_pos (m.wp x) (sub_pos.mpr (hl.trans hr))
  have h := m.difference hx hl hr he
  constructor
  · rw [← sub_neg,← mul_lt_mul_iff_left₀ hh,zero_mul,h,← mul_zero (m.w x*(y-x)),mul_lt_mul_iff_right₀ hp,mul_zero]
  · rw [← sub_pos,← mul_pos_iff_of_pos_right hh,h,mul_pos_iff_of_pos_left hp]

theorem test_increases (hl : x < m.b) (hr : m.b < y) (hx : X < x) (hy : y < Y)
    (hw : 0 < m.W X) (hv : 0 < m.W y) : m.test x y < m.test X Y := by
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (hx.trans hl)
  have h₄ := sub_pos.mpr (hr.trans hy)
  have hs : m.gauge X Y < m.gauge x y := by
    refine lt_trans (b := m.gauge X y) ?_ ?_
    · rw [gauge,gauge,div_lt_div_iff₀ (mul_pos h₃ h₄) (mul_pos h₃ h₂)]
      unfold W at hw
      linarith only [mul_pos (mul_pos h₃ hw) (sub_pos.mpr hy)]
    · rw [gauge,gauge,div_lt_div_iff₀ (mul_pos h₃ h₂) (mul_pos h₁ h₂)]
      unfold W at hv
      linarith only [mul_pos (mul_pos h₂ hv) (sub_pos.mpr hx)]
  unfold test
  linarith only [mul_lt_mul_of_neg_left hs (neg_neg_of_pos (mul_pos m.good (sub_pos.mpr m.beyond)))]
end Model

end InvariantBranch
end PositiveCycles
