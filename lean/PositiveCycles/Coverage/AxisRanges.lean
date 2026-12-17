/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Winding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The full intervals for the two lifts from the origin

The face inequalities permit tangencies. The principal logarithm is
used only at the common vertex, where either branch ensures nonvanishing.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Triangle
open scoped unitInterval

variable {f : Field} {R : ℝ} {b l d g : C(I, ℂ)}

theorem axis_origin (hf : Faces f) :
    (Complex.log (value f 0)).im ∈ Icc 0 (π/2) := by
  rw [Complex.log_im]
  refine ⟨Complex.arg_nonneg_iff.mpr ?_, Complex.arg_le_pi_div_two_iff.mpr (.inl ?_)⟩
  · rw [value_im]
    exact hf.2 0 le_rfl
  · rw [value_re]
    exact hf.1 0 le_rfl

theorem bottom_range (hr : 0 < R) (hf : Faces f)
    (hb : Branch f (bottom R) (Complex.log (value f 0)) b) (t : I) :
    (b t).im ∈ Icc 0 π := by
  refine ⟨?_, upper_bottom hr hf hb t⟩
  have hs (u : I) : 0 ≤ sin (b u).im := by
    have he : 0 ≤ f.Q.eval (bottom R u) := hf.2 _ (mul_nonneg hr.le u.2.1)
    rw [hb.imag_eq] at he
    exact nonneg_of_mul_nonneg_right he (exp_pos _)
  have hi : 0 ≤ (b 0).im := by rw [hb.1]; exact (axis_origin hf).1
  by_contra! ht
  have hm : -π/2 < (b t).im := by
    by_contra! hc
    obtain ⟨u, hu⟩ := angles b t 0 hc (by linarith [pi_pos])
    have hn := hs u
    rw [hu, neg_div, sin_neg, sin_pi_div_two] at hn
    norm_num at hn
  exact (sin_neg_of_neg_of_neg_pi_lt ht (by linarith [pi_pos])).not_ge (hs t)

theorem left_range (hr : 0 < R) (hf : Faces f)
    (hl : Branch f (left R) (Complex.log (value f 0)) l) (t : I) :
    (l t).im ∈ Icc (-(π/2)) (π/2) := by
  refine ⟨lower_left hr hf hl t, ?_⟩
  have hc (u : I) : 0 ≤ cos (l u).im := by
    have he : 0 ≤ f.P.eval (left R u) := hf.1 _ (mul_nonneg hr.le u.2.1)
    rw [hl.real_eq] at he
    exact nonneg_of_mul_nonneg_right he (exp_pos _)
  have hi : (l 0).im ≤ π/2 := by rw [hl.1]; exact (axis_origin hf).2
  by_contra! ht
  have hm : (l t).im < π := by
    by_contra! hn
    obtain ⟨u, hu⟩ := angles l 0 t (by linarith [pi_pos]) hn
    have hh := hc u
    rw [hu, cos_pi] at hh
    norm_num at hh
  exact (cos_neg_of_pi_div_two_lt_of_lt ht (by linarith [pi_pos])).not_ge (hc t)

theorem axes_change (hr : 0 < R) (hf : Faces f)
    (hb : Branch f (bottom R) (Complex.log (value f 0)) b)
    (hl : Branch f (left R) (Complex.log (value f 0)) l) :
    (b 1).im - (l 1).im ≤ 3*π/2 := by
  linarith [(bottom_range hr hf hb 1).2, (left_range hr hf hl 1).1]

end Coverage
end PositiveCycles
