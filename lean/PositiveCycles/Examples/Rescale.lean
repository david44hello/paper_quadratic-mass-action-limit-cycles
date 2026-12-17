/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Sources
public import PositiveCycles.Examples.ProductBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cancellation of the four independent positive rates -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def Excess (a b c d : ℝ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 9*a*d < b*c

theorem Single.integer {x y : ℝ} {i j : ℕ} (h : Single i j x y) :
    ∃ (r : ℝ) (a e : ℤ), 0 < r ∧ -(i:ℤ) ≤ a ∧ -(j:ℤ) ≤ e ∧ a+e ≤ 3-i-j ∧
      x = r*a ∧ y = r*e := by
  obtain ⟨r,k,l,hr,hb,hx,hy⟩ := h
  refine ⟨r,(k:ℤ)-i,(l:ℤ)-j,hr,by omega,by omega,by omega,?_,?_⟩
  · push_cast
    exact hx
  · push_cast
    exact hy

theorem Excess.rescale {x y z w a b c d : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (h : Excess (x*y*a) (x*w*b) (z*y*c) (z*w*d)) : Excess a b c d := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  refine ⟨pos_of_mul_pos_right ha (by positivity),pos_of_mul_pos_right hb (by positivity),
    pos_of_mul_pos_right hc (by positivity),pos_of_mul_pos_right hd (by positivity),?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ x*y*z*w by positivity)
  convert he using 1 <;> ring

theorem vector_bound {a b c d e f g h : ℝ}
    (hu' : Single 0 0 a e) (hv' : Single 1 0 b f) (hw' : Single 0 2 c g) (hz' : Single 1 1 d h)
    (hn : b < 0 ∨ d < 0) :
    ¬ Excess (a*f-e*b) (e*d-a*h) (c*f-g*b) (g*d-c*h) := by
  obtain ⟨u,A,E',hu,ha,he,hae,rfl,rfl⟩ := hu'.integer
  obtain ⟨v,B',F,hv,hb,hf,hbf,rfl,rfl⟩ := hv'.integer
  obtain ⟨w,C',G,hw,hc,hg,hcg,rfl,rfl⟩ := hw'.integer
  obtain ⟨z,D,H',hz,hd,hh,hdh,rfl,rfl⟩ := hz'.integer
  norm_num at ha he hae hb hf hbf hc hg hcg hd hh hdh
  have hneg : B' < 0 ∨ D < 0 := by
    rcases hn with h|h
    · left
      exact_mod_cast neg_of_mul_neg_right h hv.le
    · right
      exact_mod_cast neg_of_mul_neg_right h hz.le
  intro h
  have hexc : Excess ((A*F-E'*B' : ℤ) : ℝ) ((E'*D-A*H' : ℤ) : ℝ)
      ((C'*F-G*B' : ℤ) : ℝ) ((G*D-C'*H' : ℤ) : ℝ) := by
    apply Excess.rescale hu hv hw hz
    push_cast
    convert h using 1 <;> ring
  obtain ⟨hp,hq,hr,hs,ht⟩ := hexc
  norm_cast at hp hq hr hs ht
  exact (product_bound ha he hae hb hf hbf hc hg hcg hd hh hdh hneg hp hq hr hs).not_gt ht

end PositiveCycles.Examples
