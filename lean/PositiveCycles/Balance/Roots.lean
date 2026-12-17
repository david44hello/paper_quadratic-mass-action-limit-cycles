/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Balance.Factor
public import PositiveCycles.Four.Signs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Bracketing four simple roots by values on both half-lines -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Balance

open Four

variable {a b c d e : ℝ} {I : Set ℝ}

theorem opposite_sample {f : ℝ → ℝ} (ha : a ≠ 0) (hs : BothSigns f I) :
    ∃ x ∈ I, a * f x < 0 := by
  obtain ⟨⟨x,hx,h₁⟩,y,hy,h₂⟩ := hs
  rcases ha.lt_or_gt with hn|hp
  · exact ⟨y,hy,mul_neg_of_neg_of_pos hn h₂⟩
  · exact ⟨x,hx,mul_neg_of_pos_of_neg hp h₁⟩

/-- Follow the ray through x. The reversal of the coefficients gives
a second sign change on a bounded interval beyond x. -/
theorem bracket (ha : 0 < a*e) {x : ℝ} (hx : x ≠ 0) (h : a*quartic a b c d e x < 0) :
    ∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1,
      quartic a b c d e (s*x) = 0 ∧ quartic a b c d e (x/t) = 0 := by
  have hn := left_ne_zero_of_mul ha.ne'
  let p := fun t => a*quartic a b c d e (t*x)
  let q := fun t => a*quartic e (d*x) (c*x^2) (b*x^3) (a*x^4) t
  have hp : Continuous p := by unfold p quartic; fun_prop
  have hq : Continuous q := by unfold q quartic; fun_prop
  have he (t : ℝ) (ht : t ≠ 0) : q t = a*t^4*quartic a b c d e (x/t) := by
    unfold q quartic
    field_simp
    ring
  have hp₀ : 0 < p 0 := by simpa [p,quartic] using ha
  have hp₁ : p 1 < 0 := by simpa [p] using h
  have hq₀ : 0 < q 0 := by
    have hh := mul_pos (sq_pos_of_ne_zero hn) (pow_pos (sq_pos_of_ne_zero hx) 2)
    convert hh using 1
    unfold q quartic
    ring
  have hq₁ : q 1 < 0 := by simpa [he 1 one_ne_zero] using h
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Ioo' zero_le_one hp.continuousOn
    (show 0 ∈ Ioo (p 1) (p 0) from ⟨hp₁,hp₀⟩)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo' zero_le_one hq.continuousOn
    (show 0 ∈ Ioo (q 1) (q 0) from ⟨hq₁,hq₀⟩)
  rw [he t ht.1.ne'] at ht'
  exact ⟨s,hs,t,ht,(mul_eq_zero.mp hs').resolve_left hn,
    (mul_eq_zero.mp ht').resolve_left (mul_ne_zero hn (pow_ne_zero _ ht.1.ne'))⟩

theorem four_roots (ha : 0 < a*e) (hl : BothSigns (quartic a b c d e) (Iio 0))
    (hr : BothSigns (quartic a b c d e) (Ioi 0)) :
    ∃ i j k l : ℝ, i < j ∧ j < 0 ∧ 0 < k ∧ k < l ∧
      ∀ x : ℝ, quartic a b c d e x = a*(x-i)*(x-j)*(x-k)*(x-l) := by
  have hn := left_ne_zero_of_mul ha.ne'
  obtain ⟨x,hx,hx'⟩ := opposite_sample hn hl
  obtain ⟨y,hy,hy'⟩ := opposite_sample hn hr
  change x < 0 at hx
  change 0 < y at hy
  obtain ⟨s,hs,t,ht,hj,hi⟩ := bracket ha hx.ne hx'
  obtain ⟨u,hu,v,hv,hk,hl'⟩ := bracket ha hy.ne' hy'
  have h₁ : x/t < s*x := by
    apply (div_lt_iff₀ ht.1).mpr
    rw [mul_right_comm]
    have hst : s*t < 1 := (mul_lt_of_lt_one_right hs.1 ht.2).trans hs.2
    simpa only [one_mul] using mul_lt_mul_of_neg_right hst hx
  have h₂ := mul_neg_of_pos_of_neg hs.1 hx
  have h₃ := mul_pos hu.1 hy
  have h₄ : u*y < y/v := by
    apply (lt_div_iff₀ hv.1).mpr
    rw [mul_right_comm]
    have huv : u*v < 1 := (mul_lt_of_lt_one_right hu.1 hv.2).trans hu.2
    simpa only [one_mul] using mul_lt_mul_of_pos_right huv hy
  exact ⟨_,_,_,_,h₁,h₂,h₃,h₄,factor h₁ (h₂.trans h₃) h₄ hi hj hk hl'⟩

end Balance
end PositiveCycles
