/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Algebra
public import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Real quadratic restrictions with one negative value -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

theorem positive_discriminant {a b c : ℝ} (ha : a ≠ 0) (hc : c < 0)
    (h : 0 < a ∨ ∃ t : ℝ, 0 < a * (t*t) + b*t + c) : 0 < discrim a b c := by
  unfold discrim
  rcases lt_or_gt_of_ne ha with han | hap
  · obtain ⟨t, ht⟩ := h.resolve_left han.not_gt
    linarith only [sq_nonneg (2*a*t+b), mul_neg_of_neg_of_pos han ht]
  · linarith only [sq_nonneg b, mul_neg_of_pos_of_neg hap hc]

/-- A negative constant term and either a positive leading term or a
positive value suffice to exhibit two distinct simple nonzero roots. -/
theorem two_simple_roots {a b c : ℝ} (ha : a ≠ 0) (hc : c < 0)
    (h : 0 < a ∨ ∃ t : ℝ, 0 < a * (t*t) + b*t + c) :
    ∃ u v : ℝ, u ≠ v ∧ (∀ t, a * (t*t) + b*t + c = 0 ↔ t = u ∨ t = v) ∧
      ∀ t, a * (t*t) + b*t + c = 0 → t ≠ 0 ∧ 2*a*t+b ≠ 0 := by
  have hd := positive_discriminant ha hc h
  let s := Real.sqrt (discrim a b c)
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have he : discrim a b c = s * s := (Real.mul_self_sqrt hd.le).symm
  refine ⟨(-b+s)/(2*a), (-b-s)/(2*a), ?_, quadratic_eq_zero_iff ha he, ?_⟩
  · intro h'
    have hh := (div_left_inj' (mul_ne_zero two_ne_zero ha)).mp h'
    linarith
  · intro t ht
    constructor
    · rintro rfl
      simp [hc.ne] at ht
    · intro hz
      rw [discrim_eq_sq_of_quadratic_eq_zero ht, hz] at hd
      norm_num at hd

theorem Quad.two_intersections {p : Quad} {z v : Point} (ha : p.top v ≠ 0)
    (hz : p.eval z < 0) (h : 0 < p.top v ∨ ∃ t : ℝ, 0 < p.eval (z + t • v)) :
    ∃ s t : ℝ, s ≠ t ∧ (∀ u : ℝ, p.eval (z + u • v) = 0 ↔ u = s ∨ u = t) ∧
      ∀ u : ℝ, p.eval (z + u • v) = 0 → u ≠ 0 ∧ p.slope (z + u • v) v ≠ 0 := by
  have hh : 0 < p.top v ∨ ∃ t : ℝ, 0 < p.top v * (t*t) + p.slope z v * t + p.eval z := by
    simpa only [along] using h
  obtain ⟨s, t, hst, he, hp⟩ := two_simple_roots ha hz hh
  exact ⟨s, t, hst, by simpa only [along] using he, by simpa only [along, slope_along] using hp⟩

end PositiveCycles
