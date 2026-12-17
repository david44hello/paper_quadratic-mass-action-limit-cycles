/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.AxisArguments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The coordinate triangle has boundary winding at most one

If the winding were at least two, the diagonal argument lift would pass
through 3π/2, 5π/2 and 7π/2. Thus the first component would have three
distinct zeros on a line. It cannot vanish identically since the lift
also passes through 2π. All intervals include both endpoints.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Triangle
open scoped unitInterval
open Real

variable {f : Field} {R : ℝ} {n : ℤ}

theorem quadratic_three {a b c u v w : ℝ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : a*(u*u)+b*u+c = 0) (hv : a*(v*v)+b*v+c = 0) (hw : a*(w*w)+b*w+c = 0)
    (t : ℝ) : a*(t*t)+b*t+c = 0 := by
  have e₁ : a*(u+v)+b = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr huv)
    linear_combination hu - hv
  have e₂ : a*(u+w)+b = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr huw)
    linear_combination hu - hw
  have ha : a = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hvw)
    linear_combination e₁ - e₂
  subst a
  simp only [zero_mul, zero_add] at e₁ hu ⊢
  simpa [e₁] using hu

theorem diagonal_bound {d : C(I, ℂ)} {a : ℂ} (hd : Branch f (diagonal R) a d)
    (h₀ : (d 0).im ≤ π/2 + π) : (d 1).im < π/2 + π + 2*π := by
  by_contra! h₁
  obtain ⟨u, hu⟩ := angles d 0 1 h₀ (by linarith [pi_pos])
  obtain ⟨v, hv⟩ := angles d 0 1 (show (d 0).im ≤ π/2 + 2*π by linarith [pi_pos])
    (by linarith [pi_pos])
  obtain ⟨w, hw⟩ := angles d 0 1 (by linarith [pi_pos]) h₁
  obtain ⟨t, ht⟩ := angles d 0 1 (show (d 0).im ≤ 2*π by linarith [pi_pos]) (by linarith [pi_pos])
  have huv : (u : ℝ) ≠ v := by
    intro e
    rw [Subtype.ext e] at hu
    linarith [pi_pos]
  have huw : (u : ℝ) ≠ w := by
    intro e
    rw [Subtype.ext e] at hu
    linarith [pi_pos]
  have hvw : (v : ℝ) ≠ w := by
    intro e
    rw [Subtype.ext e] at hv
    linarith [pi_pos]
  have zu : f.P.eval (diagonal R u) = 0 := by rw [hd.real_eq, hu, cos_add_pi, cos_pi_div_two]; ring
  have zv : f.P.eval (diagonal R v) = 0 := by rw [hd.real_eq, hv, cos_add_two_pi, cos_pi_div_two]; ring
  have zw : f.P.eval (diagonal R w) = 0 := by
    rw [hd.real_eq, hw, cos_add_two_pi, cos_add_pi, cos_pi_div_two]
    ring
  have zt : f.P.eval (diagonal R t) = 0 := by
    simp only [diagonal, Quad.along] at zu zv zw ⊢
    exact quadratic_three huv huw hvw zu zv zw _
  rw [hd.real_eq, ht, cos_two_pi, mul_one] at zt
  exact (exp_pos _).ne' zt

theorem Winds.le_one (h : Winds f R n) (hR : 0 < R) (hf : Faces f) : n ≤ 1 := by
  obtain ⟨b, d, l, hb, hd, hl, he⟩ := h
  have hu := upper_bottom hR hf hb 1
  have hv := lower_left hR hf hl 1
  have hd' := diagonal_bound hd (by rw [hd.1]; linarith [pi_pos])
  by_contra! hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  linarith [mul_le_mul_of_nonneg_right hn' two_pi_pos.le]

/-- The winding lemma for every quadratic field satisfying the weak
face inequalities and having no zero on the boundary. -/
theorem winding_le_one (f : Field) (R : ℝ) (hR : 0 < R) (hf : Faces f)
    (h : Regular f R) : ∃! n : ℤ, Winds f R n ∧ n ≤ 1 := by
  obtain ⟨n, hn, hu⟩ := winds_unique f R h
  exact ⟨n, ⟨hn, hn.le_one hR hf⟩, fun _ hm => hu _ hm.1⟩

end Triangle
end PositiveCycles
