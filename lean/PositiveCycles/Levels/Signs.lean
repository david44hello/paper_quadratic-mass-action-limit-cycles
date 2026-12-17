/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Levels.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Endpoint signs and witnesses of strict negativity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Levels

open Cherkas Balance

variable {f : Field} {p q : Point} {a c x y : ℝ}

theorem span_ne (hf : Regular f p q) (hs : OccupiedSides f) : span f ≠ 0 :=
  sub_ne_zero.mpr (endpoints_ne hf hs).symm

theorem endpoint_pos (hf : Regular f p q) : 0 < atZero f ∧ 0 < atInfinity f := by
  have hp := hf.1.power.1
  have hm := sub_pos.mpr hf.1.power.2
  have hn := neg_pos.mpr hf.1.leading
  have hb := hf.2.1
  unfold atZero atInfinity
  constructor <;> positivity

theorem negative (hs : OccupiedSides f) (hn : span f ≠ 0) (c : ℝ) :
    (∃ x < 0, P f c x < 0) ∧ ∃ y > 0, P f c y < 0 :=
  ⟨opposite_sample hn (hs c).1,opposite_sample hn (hs c).2⟩

theorem sample (hs : OccupiedSides f) (hn : span f ≠ 0) (ha : a ≠ 0) (c : ℝ) :
    ∃ x, 0 < a*x ∧ P f c x < 0 := by
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := negative hs hn c
  rcases ha.lt_or_gt with h|h
  · exact ⟨x,mul_pos_of_neg_of_neg h hx,hx'⟩
  · exact ⟨y,mul_pos h hy,hy'⟩

theorem radial {u : ℝ} (hx : 0 < a*x) (hu : a*u < a*y) : x*u < x*y := by
  rcases mul_pos_iff.mp hx with h|h
  · exact mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left hu h.1.le) h.2
  · have hh : y < u := lt_of_not_ge fun he => hu.not_ge (mul_le_mul_of_nonpos_left he h.1.le)
    exact mul_lt_mul_of_neg_left hh h.2

def Inward (f : Field) (a : ℝ) : Prop :=
  ∀ {x y : ℝ}, 0 < a*x → 0 < a*y → a*x < a*y → P f (atZero f) y < 0 → P f (atZero f) x < 0

def Outward (f : Field) (a : ℝ) : Prop :=
  ∀ {x y : ℝ}, 0 < a*x → 0 < a*y → a*x < a*y →
    P f (atInfinity f) x < 0 → P f (atInfinity f) y < 0

theorem P_eq (f : Field) (c : ℝ) (hx : W4 f x ≠ 0) :
    P f c x = span f * (Z f x - c) * W4 f x := by
  rw [P,level,Z,mul_assoc,sub_mul,div_mul_cancel₀ _ hx]

theorem focus_eq (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1) (c d : ℝ) :
    P f c a = P f d a := by
  simp only [P,level,(W4_zero hf.1 (focus_ne hf.1 ha)).mpr ha,mul_zero]

end Levels
end PositiveCycles
