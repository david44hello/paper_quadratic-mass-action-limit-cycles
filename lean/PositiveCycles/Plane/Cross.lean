/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Generic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # A zero with nonnegative derivative between opposite endpoint signs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Four

theorem rising {F G : ℝ → ℝ} {a b : ℝ} (hd : ∀ x, HasDerivAt F (G x) x)
    (hab : a < b) (ha : F a < 0) (hb : 0 < F b) :
    ∃ x ∈ Ioo a b, F x = 0 ∧ 0 ≤ G x := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo hab.le hc.continuousOn
    (show (0:ℝ) ∈ Ioo (F a) (F b) from ⟨ha,hb⟩)
  have hk : IsCompact (Icc a b ∩ {x | F x = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨x,⟨hx,hx'⟩,hm⟩ := hk.exists_isLeast ⟨u,Ioo_subset_Icc_self hu,he⟩
  change F x = 0 at hx'
  have hl : a < x := hx.1.lt_of_ne (by rintro rfl; exact ha.ne hx')
  refine ⟨x,⟨hl,hx.2.lt_of_ne (by rintro rfl; exact hb.ne' hx')⟩,hx',?_⟩
  by_contra! hn
  have hs := Slices.up_of_pos (hd x).neg (neg_eq_zero.mpr hx') (neg_pos.mpr hn)
  obtain ⟨y,⟨hy,hy'⟩,hyx⟩ :=
    (((hs.1.and ((eventually_gt_nhds hl).filter_mono nhdsWithin_le_nhds))).and
      eventually_mem_nhdsWithin).exists
  change y < x at hyx
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Ioo hy'.le hc.continuousOn
    (show (0:ℝ) ∈ Ioo (F a) (F y) from ⟨ha,neg_neg_iff_pos.mp hy⟩)
  have hwx := hw.2.trans hyx
  exact hwx.not_ge (hm ⟨⟨hw.1.le,hwx.le.trans hx.2⟩,hw'⟩)

theorem positive_ends {m : Form} {h : ℝ} (hh : m.a02 * m.J h < 0) :
    ∃ t > 0, 0 < m.a02 * m.J (h-t) ∧ 0 < m.a02 * m.J (h+t) := by
  let b := m.a02*(m.a11+2*m.a02*h)
  have ha := sq_pos_of_ne_zero (left_ne_zero_of_mul hh.ne)
  obtain ⟨t,ht⟩ := exists_gt (max (-(m.a02*m.J h)) ((|b|+1)/m.a02^2))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  have hp := (neg_pos.mpr hh).trans h₁
  have hT := (div_lt_iff₀ ha).mp h₂
  have h₃ := mul_lt_mul_of_pos_right ((add_le_add_left (le_abs_self b) 1).trans_lt hT) hp
  have h₄ := mul_lt_mul_of_pos_right ((add_le_add_left (neg_le_abs b) 1).trans_lt hT) hp
  refine ⟨t,hp,?_⟩
  unfold b Form.J at *
  constructor <;> linarith only [h₁,h₃,h₄]

end Plane
end PositiveCycles
