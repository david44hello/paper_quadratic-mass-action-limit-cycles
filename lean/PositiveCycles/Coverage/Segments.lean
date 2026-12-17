/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.LogPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The argument of a line segment missing the origin

A half-turn would meet the opposite ray from the initial endpoint.
Bisecting the two lifted endpoint angles gives a normal for a strict
separating half-plane through zero.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Triangle
open scoped unitInterval

variable {g : C(I, ℂ)}

/-- An angular difference of either sign of π gives a negative real ratio. -/
theorem negative_ratio {a b : ℂ} (h : a.im - b.im = π ∨ a.im - b.im = -π) :
    Complex.exp a = -(exp (a - b).re : ℂ) * Complex.exp b := by
  have he : Complex.exp (a - b) = -(exp (a - b).re : ℂ) := by
    apply Complex.ext <;> rcases h with hh | hh <;>
      simp [Complex.exp_re, Complex.exp_im, Complex.sub_im, hh, cos_pi, sin_pi]
  rw [← he, Complex.exp_sub, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

theorem segment_change {u v : ℂ} (h : ∀ t : I, Complex.exp (g t) = u + (t : ℝ) * v) :
    |(g 1).im - (g 0).im| < π := by
  have hn (t : I) : u + (t : ℝ) * v ≠ 0 := by rw [← h]; exact Complex.exp_ne_zero _
  have he : Complex.exp (g 0) = u := by simpa using h 0
  have avoid (t : I) (ht : (g t).im - (g 0).im = π ∨ (g t).im - (g 0).im = -π) :
      False := by
    apply avoid_opposite hn t (exp_pos (g t - g 0).re)
    rw [← h t, negative_ratio ht, he]
  rw [abs_lt]
  constructor
  · by_contra! hn'
    obtain ⟨t, ht⟩ := angles g 1 0 (show (g 1).im ≤ (g 0).im - π by linarith)
      (by linarith [pi_pos])
    exact avoid t (.inr (by linarith))
  · by_contra! hn'
    obtain ⟨t, ht⟩ := angles g 0 1 (show (g 0).im ≤ (g 0).im + π by linarith [pi_pos])
      (by linarith)
    exact avoid t (.inl (by linarith))

theorem constant_change {u : ℂ} (h : ∀ t : I, Complex.exp (g t) = u) :
    (g 1).im - (g 0).im = 0 := by
  have he := increment_eq g.continuous (continuous_const (y := g 0))
    (fun t => (h t).trans (h 0).symm) 0 1
  simpa using congrArg Complex.im he

theorem positive_endpoints {u v w : ℂ} (hu : 0 < (w * u).re)
    (hv : 0 < (w * (u + v)).re) (t : I) : 0 < (w * (u + (t : ℝ) * v)).re := by
  have he : (w * (u + (t : ℝ) * v)).re =
      (1 - (t : ℝ)) * (w * u).re + (t : ℝ) * (w * (u + v)).re := by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he]
  rcases t.2.2.eq_or_lt with ht | ht
  · simpa [ht] using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) hu) (mul_nonneg t.2.1 hv.le)

theorem segment_half_plane {u v : ℂ} (h : ∀ t : I, u + (t : ℝ) * v ≠ 0) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ t : I, 0 < (w * (u + (t : ℝ) * v)).re := by
  obtain ⟨k, hk⟩ := log_path (by fun_prop) h
  have ha := abs_lt.mp (segment_change hk)
  let m := ((k 0).im + (k 1).im) / 2
  let w := Complex.exp (-(m : ℂ) * Complex.I)
  have pos (t : I) (ht : (k t).im - m ∈ Ioo (-(π/2)) (π/2)) :
      0 < (w * (u + (t : ℝ) * v)).re := by
    unfold w
    rw [← hk t, ← Complex.exp_add, Complex.exp_re]
    refine mul_pos (exp_pos _) (cos_pos_of_mem_Ioo ?_)
    simpa [sub_eq_neg_add] using ht
  refine ⟨w, Complex.exp_ne_zero _, positive_endpoints ?_ ?_⟩
  · simpa using pos 0 (by unfold m; constructor <;> linarith [ha.1, ha.2])
  · simpa using pos 1 (by unfold m; constructor <;> linarith [ha.1, ha.2])

end Coverage
end PositiveCycles
