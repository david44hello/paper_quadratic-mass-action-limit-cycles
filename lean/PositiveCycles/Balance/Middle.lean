/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Balance.Expansion
import Mathlib.Tactic.Ring

/-! # Four real roots at every strict intermediate level -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Balance

open Cherkas Four

variable {f : Field} {p q : Point}

theorem endpoints_ne (hf : Regular f p q) (hs : OccupiedSides f) :
    atZero f ≠ atInfinity f := by
  intro he
  obtain ⟨b,d,heq⟩ := expansion hf (atZero f)
  obtain ⟨hl,hr⟩ := hs (atZero f)
  apply no_square_affine isPreconnected_Iio isPreconnected_Ioi
    (Set.disjoint_left.mpr (fun x hx hy => (show x < 0 from hx).not_ge (show 0 < x from hy).le))
    hl hr (a := b) (b := d) (r := 0)
  intro x
  rw [heq,← he,quartic]
  ring

theorem middle_roots (hf : Regular f p q) (hs : OccupiedSides f)
    {c : ℝ} (hc : c ∈ Set.uIoo (atZero f) (atInfinity f)) :
    ∃ i j k l : ℝ, i < j ∧ j < 0 ∧ 0 < k ∧ k < l ∧
      ∀ x : ℝ, level f c x =
        (-f.Q.xx)*(atInfinity f - c)*(x-i)*(x-j)*(x-k)*(x-l) := by
  obtain ⟨b,d,he⟩ := expansion hf c
  obtain ⟨hl,hr⟩ := hs c
  rw [he] at hl hr ⊢
  apply four_roots _ hl hr
  have hx := neg_pos.mpr hf.1.leading
  have hy := hf.1.power.1
  rcases le_total (atZero f) (atInfinity f) with h|h
  · rw [Set.uIoo,inf_eq_left.mpr h,sup_eq_right.mpr h] at hc
    exact mul_pos (mul_pos hx (sub_pos.mpr hc.2)) (mul_pos hy (sub_pos.mpr hc.1))
  · rw [Set.uIoo,inf_eq_right.mpr h,sup_eq_left.mpr h] at hc
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx (sub_neg.mpr hc.1))
      (mul_neg_of_pos_of_neg hy (sub_neg.mpr hc.2))

end Balance
end PositiveCycles
