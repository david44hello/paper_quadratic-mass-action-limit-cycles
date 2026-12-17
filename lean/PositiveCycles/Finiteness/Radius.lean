/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.GraphLeg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Strict order of potential radius on each wing -/

@[expose] public section
noncomputable section
namespace PositiveCycles.GraphFrame
open Set Filter Topology Plane Cherkas Escape

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

theorem radius_eq (f : Field) (a : ℝ) : radius f a a = 0 := by
  simp [radius,potential]

theorem radius_strict (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hs : s = 1 ∨ s = -1) {u v : ℝ} (hu : 0 < a*u) (hv : 0 < a*v)
    (hx : 0 ≤ s*(a-u)) (hy : s*(a-u) < s*(a-v)) : radius f a u < radius f a v := by
  refine Real.sqrt_lt_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (GraphFrame.potential_nonneg hf ha hu)) (mul_lt_mul_of_pos_left ?_ (by norm_num))
  have hr := (restoring hf ha).2
  rcases hs with rfl|rfl
  · have h₁ : v < u := by linarith only [hy]
    have h₂ : u ≤ a := by linarith only [hx]
    have hg (t) (ht : t ∈ Icc v u) : 0 < a*t :=
      segment_side hv (by rw [uIcc_of_ge (h₁.le.trans h₂)]; exact ⟨ht.1,ht.2.trans h₂⟩)
    apply Lienard.fall h₁ (fun t ht => (potential_deriv f (hg t ht)).continuousAt.continuousWithinAt)
    intro t ht
    have h := hg _ (Ioo_subset_Icc_self ht)
    have he := ht.2.trans_le h₂
    exact ⟨_,neg_of_mul_pos_right (hr _ h he.ne) (sub_nonpos.mpr he.le),potential_deriv f h⟩
  · have h₁ : u < v := by linarith only [hy]
    have h₂ : a ≤ u := by linarith only [hx]
    have hg (t) (ht : t ∈ Icc u v) : 0 < a*t :=
      segment_side hv (by rw [uIcc_of_le (h₂.trans h₁.le)]; exact ⟨h₂.trans ht.1,ht.2⟩)
    apply Lienard.rise h₁ (fun t ht => (potential_deriv f (hg t ht)).continuousAt.continuousWithinAt)
    intro t ht
    have h := hg _ (Ioo_subset_Icc_self ht)
    have he := h₂.trans_lt ht.1
    exact ⟨_,pos_of_mul_pos_right (hr _ h he.ne') (sub_nonneg.mpr he.le),potential_deriv f h⟩

def sideMap (f : Field) (a : ℝ) (x : ℝ → ℝ) (w : ℝ) := radius f a (x (primitive f a-w))

theorem nonneg (b : Branch f a s C l h x) {t : ℝ} (ht : t ∈ Icc l h) :
    0 ≤ s*(a-x t) := by
  rcases ht.1.eq_or_lt with he|he
  · simp [← he,b.start]
  rcases ht.2.eq_or_lt with hh|hh
  · simp [hh,b.finish]
  exact (b.width t ⟨he,hh⟩).le

theorem below (b : Branch f a s C l h x) {t : ℝ} (ht : t ∈ Ioo l h) : x t ≠ a := by
  intro he
  have hd := b.width t ht
  simp [he] at hd

end PositiveCycles.GraphFrame
