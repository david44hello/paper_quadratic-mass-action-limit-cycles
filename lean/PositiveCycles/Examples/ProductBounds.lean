/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Four integer reaction vectors with products of total size at most three -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

section
variable {a b c d e f g h : ℤ}

private theorem nonnegative_linear (ha : 0 ≤ a) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hf : 0 ≤ f) (hbf : b+f ≤ 2) (hcg : c+g ≤ 1) (hh : -1 ≤ h)
    (hp : 0 < a*f-e*b) (hq : 0 < e*(-1)-a*h)
    (hs : 0 < g*(-1)-c*h) :
    (e*(-1)-a*h)*(c*f-g*b) ≤ 9*(a*f-e*b)*(g*(-1)-c*h) := by
  have hneg : h = -1 := by
    by_contra h₀
    have h' : 0 ≤ h := by omega
    nlinarith [mul_nonneg ha h']
  subst h
  have hf' : 0 < f := by
    by_contra hf₀
    have : f = 0 := by omega
    rw [this,mul_zero] at hp
    linarith [mul_nonneg he hb]
  have hle : b ≤ f := by omega
  have hag : 0 ≤ a-e := by linarith
  have hg : g ≤ 0 := by omega
  have hp' : (a-e)*f ≤ a*f-e*b := by nlinarith [mul_nonneg he (sub_nonneg.mpr hle)]
  have hr' : c*f-g*b ≤ (c-g)*f := by nlinarith [mul_nonneg (neg_nonneg.mpr hg) (sub_nonneg.mpr hle)]
  have hs' : 0 < c-g := by linarith
  calc
    _ = (a-e)*(c*f-g*b) := by ring
    _ ≤ (a-e)*((c-g)*f) := mul_le_mul_of_nonneg_left hr' hag
    _ = (a-e)*f*(c-g) := by ring
    _ ≤ (a*f-e*b)*(c-g) := mul_le_mul_of_nonneg_right hp' hs'.le
    _ ≤ _ := by nlinarith [mul_pos hp hs']

private theorem negative_linear (ha : 0 ≤ a) (he : 0 ≤ e) (hae : a+e ≤ 3)
    (hf : 0 ≤ f) (hf' : f ≤ 3) (hc : 0 ≤ c) (hg : -2 ≤ g) (hcg : c+g ≤ 1)
    (hh : -1 ≤ h) (hdh : d+h ≤ 1)
    (hp : 0 < a*f+e) (hq : 0 < e*d-a*h) (hr : 0 < c*f+g) (hs : 0 < g*d-c*h) :
    (e*d-a*h)*(c*f+g) ≤ 9*(a*f+e)*(g*d-c*h) := by
  have hsa : 1 ≤ g*d-c*h := hs
  have hq' : e*d-a*h ≤ e*d+a := by nlinarith [mul_nonneg ha (show 0 ≤ h+1 by omega)]
  by_cases hg' : 0 < g
  · have heq : g = 1 := by omega
    have hc' : c = 0 := by omega
    subst g c
    simp only [zero_mul,one_mul,sub_zero,zero_add,mul_one] at hs ⊢
    have hd : 1 ≤ d := hs
    have hpa : 1 ≤ a*f+e := hp
    have hq'' : e*d-a*h ≤ 3*d := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hd),mul_le_mul_of_nonneg_right hae hs.le]
    nlinarith [mul_le_mul_of_nonneg_right hpa hs.le]
  have hfp : 1 ≤ f := by
    by_contra hh'
    have : f = 0 := by omega
    rw [this,mul_zero,zero_add] at hr
    exact hg' hr
  have haf : a ≤ a*f := by simpa using mul_le_mul_of_nonneg_left hfp ha
  by_cases hd : d ≤ 1
  · have hq'' : e*d-a*h ≤ a*f+e := by nlinarith [mul_le_mul_of_nonneg_left hd he]
    have hr' : c*f+g ≤ 9 := by nlinarith [mul_le_mul (show c ≤ 3 by omega) hf' hf (by decide)]
    have hl := mul_le_mul hq'' hr' hr.le hp.le
    nlinarith [mul_le_mul_of_nonneg_left hsa hp.le]
  · have hd' : d = 2 := by omega
    have hh' : h = -1 := by omega
    subst d h
    have hc' : c = 1 := by omega
    have hg'' : g = 0 := by omega
    subst c g
    have hq'' : e*2-a*(-1) ≤ 2*(a*f+e) := by linarith
    have hl := mul_le_mul hq'' hf' hf (by linarith)
    linarith

end

theorem product_bound {a b c d e f g h : ℤ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hae : a+e ≤ 3)
    (hb : -1 ≤ b) (hf : 0 ≤ f) (hbf : b+f ≤ 2)
    (hc : 0 ≤ c) (hg : -2 ≤ g) (hcg : c+g ≤ 1)
    (hd : -1 ≤ d) (hh : -1 ≤ h) (hdh : d+h ≤ 1) (hneg : b < 0 ∨ d < 0)
    (hp : 0 < a*f-e*b) (hq : 0 < e*d-a*h) (hr : 0 < c*f-g*b) (hs : 0 < g*d-c*h) :
    (e*d-a*h)*(c*f-g*b) ≤ 9*(a*f-e*b)*(g*d-c*h) := by
  by_cases hb' : 0 ≤ b
  · have hd' : d = -1 := by omega
    subst d
    exact nonnegative_linear ha he hb' hf hbf hcg hh hp hq hs
  · have hb'' : b = -1 := by omega
    subst b
    simp only [mul_neg_one,sub_neg_eq_add] at hp hr ⊢
    exact negative_linear ha he hae hf (by omega) hc hg hcg hh hdh hp hq hr hs

end PositiveCycles.Examples
