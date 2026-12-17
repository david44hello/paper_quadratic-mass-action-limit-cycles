/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bounds on the two lifted axis arguments, including tangencies -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Triangle
open scoped unitInterval
open Real

variable {f : Field} {R : ℝ} {n : ℤ}

variable {a : ℂ} {p : I → Point} {g : C(I, ℂ)}

theorem Branch.real_eq (h : Branch f p a g) (t : I) :
    f.P.eval (p t) = exp (g t).re * cos (g t).im := by
  rw [← Complex.exp_re, h.2, value_re]

theorem Branch.imag_eq (h : Branch f p a g) (t : I) :
    f.Q.eval (p t) = exp (g t).re * sin (g t).im := by
  rw [← Complex.exp_im, h.2, value_im]

theorem angles (g : C(I, ℂ)) (x y : I) {a : ℝ} (hx : (g x).im ≤ a) (hy : a ≤ (g y).im) :
    ∃ t, (g t).im = a :=
  intermediate_value_univ x y (Complex.continuous_im.comp g.continuous) ⟨hx, hy⟩

theorem upper_bottom (hR : 0 < R) (hf : Faces f)
    (h : Branch f (bottom R) (Complex.log (value f 0)) g) (t : I) : (g t).im ≤ π := by
  have hs (u : I) : 0 ≤ sin (g u).im := by
    have he : 0 ≤ f.Q.eval (bottom R u) := hf.2 _ (mul_nonneg hR.le u.2.1)
    rw [h.imag_eq] at he
    exact nonneg_of_mul_nonneg_right he (exp_pos _)
  have hi : (g 0).im ≤ π := by rw [h.1, Complex.log_im]; exact Complex.arg_le_pi _
  by_contra! ht
  have hm : (g t).im < π/2 + π := by
    by_contra! hc
    obtain ⟨u, hu⟩ := angles g 0 t (by linarith [pi_pos] : (g 0).im ≤ π/2 + π) hc
    have hn := hs u
    rw [hu, sin_add_pi, sin_pi_div_two] at hn
    norm_num at hn
  have hn := sin_pos_of_pos_of_lt_pi (x := (g t).im - π) (by linarith) (by linarith [pi_pos])
  rw [sin_sub_pi] at hn
  linarith [hs t]

theorem lower_left (hR : 0 < R) (hf : Faces f)
    (h : Branch f (left R) (Complex.log (value f 0)) g) (t : I) : -(π/2) ≤ (g t).im := by
  have hc (u : I) : 0 ≤ cos (g u).im := by
    have he : 0 ≤ f.P.eval (left R u) := hf.1 _ (mul_nonneg hR.le u.2.1)
    rw [h.real_eq] at he
    exact nonneg_of_mul_nonneg_right he (exp_pos _)
  have hi : -π < (g 0).im := by rw [h.1, Complex.log_im]; exact Complex.neg_pi_lt_arg _
  by_contra! ht
  have hm : -π < (g t).im := by
    by_contra! hn
    obtain ⟨u, hu⟩ := angles g t 0 hn hi.le
    have hh := hc u
    rw [hu, cos_neg, cos_pi] at hh
    norm_num at hh
  have hn := cos_neg_of_pi_div_two_lt_of_lt (x := -(g t).im) (by linarith) (by linarith [pi_pos])
  rw [cos_neg] at hn
  linarith [hc t]

end Triangle
end PositiveCycles
