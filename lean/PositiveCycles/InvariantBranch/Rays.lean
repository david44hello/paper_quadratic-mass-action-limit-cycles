/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Radius
public import PositiveCycles.InvariantBranch.Nested
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The comparison criterion on the left and right rays -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison

namespace Model

variable {m : Model} {x y X Y : ℝ}

theorem ordered (hx : 0 < x) (hl : x < m.b) (hr : m.b < y) (he : m.A x = m.A y)
    (hX : 0 < X) (h₁ : X < x) (h₂ : y < Y) (hE : m.A X = m.A Y) (hk : m.K y ≤ m.K x) :
    m.K Y < m.K X := by
  have hl' := h₁.trans hl
  have hr' := hr.trans h₂
  have ht := m.test_increases hl hr h₁ h₂ (m.W_pos hX hl' hr' hE).1 (m.W_pos hx hl hr he).2
  have hh := le_of_not_gt (mt (m.compare_test hx hl hr he).1.mpr hk.not_gt)
  exact (m.compare_test hX hl' hr' hE).2.mpr (hh.trans_lt ht)

theorem criterion (l : Radius m (-1)) (r : Radius m 1) :
    Criterion l.wing r.wing (m.b-1) := by
  have hh := m.beyond
  refine ⟨⟨sub_pos.mpr hh,?_,?_⟩,?_,?_⟩
  · intro i hi
    change 0 < m.D (1+ -1*i) * -1
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (m.wp _) (by linarith only [hh,hi.1])) (l.pos _ hi)) neg_one_lt_zero
  · intro i hi hn
    change 0 < (i-(m.b-1))*(m.D (1+1*i)*1)
    rw [mul_one,D,← mul_div_assoc,show 1+1*i-m.b = i-(m.b-1) by ring,
      mul_left_comm,← sq]
    exact div_pos (mul_pos (m.wp _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))) (r.pos _ hi)
  · intro i hi j hj he a ha b hb he' h₁ h₂ hk
    have hi' := Ioc_subset_Icc_self hi
    have ha' := Ioc_subset_Icc_self ha
    have hj' : j ∈ Icc 0 r.M := ⟨(sub_pos.mpr hh).le.trans hj.1.le,hj.2⟩
    have hb' : b ∈ Icc 0 r.M := ⟨hj'.1.trans h₂.le,hb.2⟩
    rw [l.coeff hi',r.coeff hj'] at hk
    rw [l.coeff ha',r.coeff hb']
    exact ordered (l.pos _ hi') (by linarith only [hh,hi.1]) (by linarith only [hj.1])
      he (l.pos _ ha') (by linarith only [h₁]) (by linarith only [h₂]) he' hk
  · intro q hq h₀ i hi j hj h ha hb
    have hi' : i ∈ Icc 0 r.M := ⟨((sub_pos.mpr hh).trans (hq.1.trans hi.1)).le,hi.2⟩
    have hj' : j ∈ Icc 0 r.M := ⟨hi'.1.trans h.le,hj.2⟩
    rw [r.coeff hi',r.coeff hj']
    exact m.tail (z := 1+1*q) (by linarith only [hq.1]) h₀
      (by linarith only [hi.1]) (by linarith only [h]) ha hb (r.good _ hi') (r.good _ hj')

end Model

end InvariantBranch
end PositiveCycles
