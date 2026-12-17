/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Leading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finding a positive value on the second line or a positive leading term -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

structure StrictFaces (f : Field) : Prop where
  left : ∀ y : ℝ, 0 ≤ y → 0 < f.P.eval (0,y)
  bottom : ∀ x : ℝ, 0 ≤ x → 0 < f.Q.eval (x,0)
  topP : 0 < f.P.yy
  topQ : 0 < f.Q.xx

theorem Line.axis_eval (l : Line) (h c t : ℝ) :
    l.eval (axis h c t) = (l.a + h*l.b)*t + (l.b*c+l.c) := by
  unfold Line.eval Line.linear axis
  simp only
  ring

theorem axis_intersection {l : Line} {a b h c : ℝ} (hab : a < b)
    (ha : l.eval (axis h c a) < 0) (hb : 0 < l.eval (axis h c b)) :
    0 < l.a + h*l.b ∧ ∃ t ∈ Ioo a b, l.eval (axis h c t) = 0 := by
  rw [l.axis_eval] at ha hb
  have hd : 0 < l.a + h*l.b := by
    apply pos_of_mul_pos_left _ (sub_pos.mpr hab).le
    linarith
  refine ⟨hd, -(l.b*c+l.c)/(l.a+h*l.b), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ hd]
    linarith
  · rw [div_lt_iff₀ hd]
    linarith
  · rw [l.axis_eval, mul_div_cancel₀ _ hd.ne', neg_add_cancel]

variable {f : Field} {a b h c : ℝ}

theorem Chord.positive_leading (H : Chord f a b h c) (hf : StrictFaces f)
    (ha : 0 < a) (hc : 0 ≤ c) : 0 < f.P.top (1,h) := by
  have hz := H.first_component 0
  simp only [axis, mul_zero, zero_add, zero_sub, mul_neg, neg_mul, neg_neg] at hz
  have hb := ha.trans H.ordered
  apply pos_of_mul_pos_left _ (mul_pos ha hb).le
  linarith [hf.left c hc]

theorem Chord.nonnegative_slope (H : Chord f a b h c) (hf : StrictFaces f)
    (ha : 0 < a) (hb : 0 < h*b+c) (hB : f.Q.top (1,h) < 0) : 0 ≤ h := by
  by_contra! hn
  let t := c / (-h)
  have ht : b < t := (lt_div_iff₀ (neg_pos.mpr hn)).mpr (by linarith)
  have hy : h*t+c = 0 := by
    have hh : -h*t = c := mul_div_cancel₀ _ (neg_pos.mpr hn).ne'
    linarith
  have hx := H.second_component t
  rw [axis, hy] at hx
  have hpos := hf.bottom t (ha.trans (H.ordered.trans ht)).le
  have hneg := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hB (sub_pos.mpr (H.ordered.trans ht))) (sub_pos.mpr ht)
  exact hneg.not_ge (hpos.le.trans_eq hx)

theorem positive_axis_between (hp : 0 < h*a+c) (hq : 0 < h*b+c)
    {t : ℝ} (ht : t ∈ Ioo a b) : 0 < h*t+c := by
  rcases le_total 0 h with hh | hh
  · linarith [mul_le_mul_of_nonneg_left ht.1.le hh]
  · linarith [mul_le_mul_of_nonpos_left ht.2.le hh]

/-- If the second branch misses the vertical ray, it must cross the
horizontal ray or give a positive leading term. -/
theorem Chord.opening (H : Chord f a b h c) (hf : StrictFaces f)
    (ha : 0 < a) (hc : 0 ≤ c) (hp : 0 < h*a+c) (hq : 0 < h*b+c)
    {l : Line} (hl : l = second f h c)
    (h₁ : l.eval (axis h c a) < 0) (h₂ : 0 < l.eval (axis h c b)) :
    0 < f.P.top l.dir ∨ ∃ z, l.eval z = 0 ∧ 0 < f.P.eval z := by
  have hA := H.positive_leading hf ha hc
  obtain ⟨hs, t, ht, he⟩ := axis_intersection H.ordered h₁ h₂
  have ht₀ := ha.trans ht.1
  have hy := positive_axis_between hp hq ht
  by_cases hx : ∃ y : ℝ, 0 ≤ y ∧ l.eval (0,y) = 0
  · obtain ⟨y, hy, hz⟩ := hx
    exact Or.inr ⟨_, hz, hf.left y hy⟩
  have hv : l.b ≤ 0 := by
    by_contra! hb
    rw [l.axis_eval] at h₁
    have hneg : l.c < 0 := by
      linarith [mul_pos hs ha, mul_nonneg hb.le hc]
    apply hx
    refine ⟨-l.c/l.b, div_nonneg (neg_pos.mpr hneg).le hb.le, ?_⟩
    simp [Line.eval, Line.linear, mul_div_cancel₀ _ hb.ne']
  rcases hv.eq_or_lt with hv0 | hv'
  · left
    have hu : 0 < l.a := by simpa [hv0] using hs
    simpa [Line.dir, hv0, Quad.top] using mul_pos hf.topP (sq_pos_of_pos hu)
  have hw : l.c < 0 := by
    by_contra! hw
    apply hx
    refine ⟨l.c / (-l.b), div_nonneg hw (neg_pos.mpr hv').le, ?_⟩
    have hmul : -l.b * (l.c / -l.b) = l.c := mul_div_cancel₀ _ (neg_pos.mpr hv').ne'
    simp only [Line.eval, Line.linear, mul_zero, zero_add]
    linarith
  have hu : 0 < l.a := by
    simp only [Line.eval, Line.linear, axis] at he
    apply pos_of_mul_pos_left _ ht₀.le
    linarith [mul_neg_of_neg_of_pos hv' hy]
  by_cases hB : f.Q.top (1,h) < 0
  · exact Or.inl (leading_positive hl hA hB hf.topP hf.topQ
      (H.nonnegative_slope hf ha hq hB) hu hv hs)
  let x := -l.c/l.a
  have hxl : l.eval (x,0) = 0 := by simp [Line.eval, Line.linear, x, mul_div_cancel₀ _ hu.ne']
  have hq' := hf.bottom x (div_pos (neg_pos.mpr hw) hu).le
  have heq := H.factor (x,0)
  rw [← hl, hxl, mul_zero, sub_eq_zero] at heq
  exact Or.inr ⟨_, hxl, pos_of_mul_pos_right ((mul_pos hA hq').trans_eq heq) (le_of_not_gt hB)⟩

end PositiveCycles
