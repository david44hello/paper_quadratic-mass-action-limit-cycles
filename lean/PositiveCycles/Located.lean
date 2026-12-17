/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Repair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retaining the location of the witness for four real intersections

The sign argument for the second line has three possible outcomes. Keeping
the coordinate of a positive value allows a perturbation that preserves it.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

variable {f : Field} {a b h c : ℝ}

theorem Chord.opening_location (H : Chord f a b h c) (hf : StrictFaces f)
    (ha : 0 < a) (hc : 0 ≤ c) (hp : 0 < h*a+c) (hq : 0 < h*b+c)
    {l : Line} (hl : l = second f h c)
    (h₁ : l.eval (axis h c a) < 0) (h₂ : 0 < l.eval (axis h c b)) :
    0 < f.P.top l.dir ∨ (∃ y, l.eval (0,y) = 0 ∧ 0 < f.P.eval (0,y)) ∨
      ∃ x, l.eval (x,0) = 0 ∧ 0 < f.P.eval (x,0) := by
  have hA := H.positive_leading hf ha hc
  obtain ⟨hs, t, ht, he⟩ := axis_intersection H.ordered h₁ h₂
  have ht₀ := ha.trans ht.1
  have hy := positive_axis_between hp hq ht
  by_cases hx : ∃ y : ℝ, 0 ≤ y ∧ l.eval (0,y) = 0
  · obtain ⟨y, hy, hz⟩ := hx
    exact Or.inr (Or.inl ⟨y, hz, hf.left y hy⟩)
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
  exact Or.inr (Or.inr ⟨x, hxl, pos_of_mul_pos_right ((mul_pos hA hq').trans_eq heq) (le_of_not_gt hB)⟩)

theorem Chord.approx_opening (H : Chord f a b h c)
    (hA : 0 < f.P.top (1,h))
    (hl : (second f h c).eval (axis h c a) < 0)
    (hr : 0 < (second f h c).eval (axis h c b))
    (hw : 0 < f.P.top (second f h c).dir ∨
      ∃ z, (second f h c).eval z = 0 ∧ 0 < f.P.eval z) :
    Approximable f (axis h c a) (axis h c b) := by
  let l := second f h c
  obtain ⟨hs, t, ht, he⟩ := axis_intersection H.ordered hl hr
  by_cases hd : f.P.top l.dir ≠ 0
  · exact subset_closure (show f ∈ {g : Field | FourSimple g ∧ Equilibrium g (axis h c a) ∧
      Equilibrium g (axis h c b)} from
        ⟨H.four_simple rfl hA hs hl hr ht he hd hw, H.left, H.right⟩)
  have hz := not_ne_iff.mp hd
  apply mem_closure_of_tendsto (pencil_tendsto f (bump f h c))
  filter_upwards [self_mem_nhdsWithin] with s hpos
  change 0 < s at hpos
  let g := pencil f (bump f h c) s
  have Hg : Chord g a b h c := ⟨H.ordered, bump_fix H.left s, bump_fix H.right s⟩
  have hA' : 0 < g.P.top (1,h) := by
    simpa only [g, pencil, bump, unchanged_leading] using hA
  have hlead : 0 < g.P.top l.dir := by
    change 0 < (f.P.pencil (lineSquare (f.P.top (1,h)) h c) s).top l.dir
    rw [Quad.top_pencil, hz, zero_add, lineSquare_top]
    apply mul_pos hpos
    apply mul_pos hA
    apply sq_pos_of_pos
    change 0 < l.a - h * -l.b
    rw [mul_neg, sub_neg_eq_add]
    exact hs
  exact ⟨Hg.four_simple (bump_second f h c s).symm hA' hs hl hr ht he hlead.ne'
    (Or.inl hlead), Hg.left, Hg.right⟩

end PositiveCycles
