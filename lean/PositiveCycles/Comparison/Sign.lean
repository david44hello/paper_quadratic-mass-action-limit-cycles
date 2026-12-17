/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Aim
import Mathlib.Tactic.Ring

/-! # The unshifted primitive is negative at the chosen focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Cherkas Balance Levels

variable {f : Field} {a x : ℝ}

theorem line_sign (f : Field) {x : ℝ} (hx : x ≠ 0) :
    x * damp f x = W2 f x * H f x := mul_div_cancel₀ _ hx

theorem coeff_id (f : Field) {x : ℝ} (hw : W4 f x ≠ 0) :
    primitive f x * damp f x = Z f x * force f x := by
  unfold primitive damp Z force
  rw [show W4 f x * H f x ^ 2 / x = W4 f x * (H f x ^ 2 / x) from mul_div_assoc _ _ _,
    ← mul_assoc,div_mul_cancel₀ _ hw]
  ring

namespace Aim
variable (d : Aim f a)
include d

theorem damping_point : ∃ b, 0 < a*b ∧ 0 < δ f a*(b-a) ∧ damp f b = 0 ∧
    ∀ x, 0 < a*x → x ≠ b → (x-b)*damp f x < 0 := by
  obtain ⟨b,hb,hn,hz,hs⟩ := d.sign
  refine ⟨b,hb,?_,hz,hs⟩
  refine (mul_ne_zero d.dir (sub_ne_zero.mpr hn)).lt_or_gt.resolve_left (fun h => ?_)
  have he := d.bot_pos.trans (d.lower hb h)
  have hw : W2 f b = 0 := by
    have hv := line_sign f (right_ne_zero_of_mul hb.ne')
    rw [hz,mul_zero] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_right (H_pos f (right_ne_zero_of_mul hb.ne')).ne'
  simp [Z,hw] at he

theorem oriented : 0 < δ f a * damp f a := by
  obtain ⟨b,_,hb,_,hs⟩ := d.damping_point
  have h := hs a (mul_self_pos.mpr d.nz) (sub_ne_zero.mp (right_ne_zero_of_mul hb.ne')).symm
  apply pos_of_mul_pos_left _ (sq_nonneg (b-a))
  convert mul_pos hb (neg_pos.mpr h) using 1
  ring

theorem negative : primitive f a < 0 := by
  have he := d.chosen.focus 0
  simp only [P,level,zero_mul,sub_zero] at he
  have ha := H_pos f d.nz
  have hd : δ f a * damp f a = span f * (W2 f a * H f a) := by
    rw [← line_sign f d.nz,δ]
    ring
  apply neg_of_mul_neg_right _ d.oriented.le
  rw [hd,primitive]
  convert mul_neg_of_neg_of_pos he (sq_pos_of_pos ha) using 1
  ring

theorem continuous_Z (hx : 0 < a*x) (hn : x ≠ a) : ContinuousAt (Z f) x := by
  have hW : Continuous (W4 f) := by unfold W4; fun_prop
  have hR : Continuous (fun t => W2 f t * R f t) := by unfold W2 R; fun_prop
  exact hR.continuousAt.div hW.continuousAt (d.noRoot x hx hn)

end Aim

end Comparison
end PositiveCycles
