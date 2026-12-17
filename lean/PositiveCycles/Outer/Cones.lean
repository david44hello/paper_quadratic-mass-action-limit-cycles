/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Subdividing a cone by the sum of two generating rays -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

abbrev Vec := ℝ × ℝ × ℝ

def test (p : Vec) := gap p.1 p.2.1 p.2.2

def Good (A B C : Vec) : Prop := ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
  (0 < a ∨ 0 < b) → 0 < test (a • A + b • B + c • C)

variable {A B C : Vec}

theorem ab (hl : Good (A+B) B C) (hr : Good A (A+B) C) : Good A B C := by
  intro a b c ha hb hc hp
  rcases le_total a b with h|h
  · have he : a • A + b • B + c • C = a • (A+B) + (b-a) • B + c • C := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    exact hl _ _ _ ha (sub_nonneg.mpr h) hc (by
      rcases ha.eq_or_lt with hh|hh
      · right; rcases hp with h'|h' <;> linarith
      · exact Or.inl hh)
  · have he : a • A + b • B + c • C = (a-b) • A + b • (A+B) + c • C := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    exact hr _ _ _ (sub_nonneg.mpr h) hb hc (by
      rcases hb.eq_or_lt with hh|hh
      · left; rcases hp with h'|h' <;> linarith
      · exact Or.inr hh)

theorem ac (hl : Good (A+C) B C) (hr : Good A B (A+C)) : Good A B C := by
  intro a b c ha hb hc hp
  rcases le_or_gt a c with h|h
  · have he : a • A + b • B + c • C = a • (A+C) + b • B + (c-a) • C := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    exact hl _ _ _ ha hb (sub_nonneg.mpr h) hp
  · have he : a • A + b • B + c • C = (a-c) • A + b • B + c • (A+C) := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    exact hr _ _ _ (sub_pos.mpr h).le hb hc (Or.inl (sub_pos.mpr h))

theorem bc (hl : Good A (B+C) C) (hr : Good A B (B+C)) : Good A B C := by
  intro a b c ha hb hc hp
  rcases le_or_gt b c with h|h
  · have he : a • A + b • B + c • C = a • A + b • (B+C) + (c-b) • C := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    exact hl _ _ _ ha hb (sub_nonneg.mpr h) hp
  · have he : a • A + b • B + c • C = a • A + (b-c) • B + c • (B+C) := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    exact hr _ _ _ ha (sub_pos.mpr h).le hc (Or.inr (sub_pos.mpr h))

def r1 : Vec := (1,1/125,0)
def r2 : Vec := (0,1,0)
def r3 : Vec := (-1,0,0)
def r4 : Vec := (0,-1,24/23)
def r5 : Vec := (1,-19/25,4/5)
def axis : Vec := (0,0,1)

end Charts.Outer
end PositiveCycles
