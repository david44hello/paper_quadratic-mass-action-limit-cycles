/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A zero strictly inside a positive chord separates determinant signs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

namespace Form
variable {m : Form} {x y u v a b t : ℝ}

theorem Mixed.signs (h : m.Mixed) :
    (∃ x y, 0 < x ∧ 0 < y ∧ m.F x y < 0) ∧ (∃ x y, 0 < x ∧ 0 < y ∧ 0 < m.F x y) := by
  constructor
  · by_contra! hn
    exact h.1 (plus_of h.2.2 hn)
  by_contra! hn
  have he : m.neg.Plus := plus_of (by simpa [neg] using h.2.2) (fun x y hx hy =>
    by rw [at_neg,neg_nonneg]; exact hn x y hx hy)
  exact h.2.1 (by simpa [Plus,Minus,neg] using he)

theorem Mixed.zero (h : m.Mixed) : ∃ x y, 0 < x ∧ 0 < y ∧ m.F x y = 0 := by
  obtain ⟨⟨x,y,hx,hy,hl⟩,⟨u,v,hu,hv,hr⟩⟩ := h.signs
  let f := fun t => m.F ((1-t)*x+t*u) ((1-t)*y+t*v)
  have hc : Continuous f := by unfold f F; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
    (show 0 ∈ Ioo (f 0) (f 1) from by simp [f,hl,hr])
  have h₁ := sub_pos.mpr ht.2
  exact ⟨_,_,add_pos (mul_pos h₁ hx) (mul_pos ht.1 hu),
    add_pos (mul_pos h₁ hy) (mul_pos ht.1 hv),he⟩

theorem Mixed.outer (h : m.Mixed) : m.a ≠ 0 ∨ m.c ≠ 0 := by
  by_contra! hn
  rcases le_total 0 m.b with hb|hb
  · exact h.1 ⟨hn.1.ge,hb,hn.2.ge⟩
  exact h.2.1 ⟨hn.1.le,hb,hn.2.le⟩

theorem Mixed.factor (h : m.Mixed) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < a) (hb : 0 < b) :
    0 < (m.a*x*a-m.c*y*b)*(m.a*u*a-m.c*v*b) := by
  have h₁ : 0 ≤ m.a^2*x*u*a^2 := by positivity
  have h₂ : 0 ≤ m.c^2*y*v*b^2 := by positivity
  have h₃ : m.a*m.c*(x*v+y*u)*a*b ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h.2.2 (by positivity)) ha.le) hb.le
  rcases h.outer with hp|hp
  · have ht : 0 < m.a^2*x*u*a^2 := by positivity
    linarith only [ht,h₂,h₃]
  · have ht : 0 < m.c^2*y*v*b^2 := by positivity
    linarith only [ht,h₁,h₃]

theorem difference (m : Form) (x y a b : ℝ) :
    m.F x y * (a*b) - m.F a b * (x*y) = (x*b-y*a)*(m.a*x*a-m.c*y*b) := by
  unfold F
  ring

theorem Mixed.crosses (h : m.Mixed) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (ht : t ∈ Ioo (0:ℝ) 1) (hn : x*v-y*u ≠ 0)
    (he : m.F ((1-t)*x+t*u) ((1-t)*y+t*v) = 0) : m.F x y * m.F u v < 0 := by
  let a := (1-t)*x+t*u
  let b := (1-t)*y+t*v
  have h₁ := sub_pos.mpr ht.2
  have ha := add_pos (mul_pos h₁ hx) (mul_pos ht.1 hu)
  have hb := add_pos (mul_pos h₁ hy) (mul_pos ht.1 hv)
  have hl := m.difference x y a b
  have hr := m.difference u v a b
  change m.F a b = 0 at he
  rw [he,zero_mul,sub_zero] at hl hr
  have hh : (x*b-y*a)*(u*b-v*a) < 0 := by
    convert neg_neg_of_pos (mul_pos (mul_pos ht.1 h₁) (sq_pos_of_ne_zero hn)) using 1
    unfold a b
    ring
  have hp := mul_neg_of_neg_of_pos hh (h.factor hx hy hu hv ha hb)
  rw [mul_mul_mul_comm,← hl,← hr,mul_mul_mul_comm] at hp
  exact neg_of_mul_neg_left hp (mul_self_nonneg _)

end Form

end Census
end PositiveCycles
