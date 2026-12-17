/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Opposite monotonicities and the single dip in the right branch -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

/-- Left and right refer to the orientation δ. Low and high are the two
endpoint levels in increasing order. The right derivative reverses at β. -/
structure Facing {C : ℝ} (L R : Wing C) (lo hi β : ℝ) : Prop where
  pos : 0 < C
  low : 0 < lo
  high : lo < hi
  fold : 0 < β
  left : ∀ r ∈ Icc 0 L.M, 0 < L.D r
  right : ∀ r ∈ Icc 0 R.M, r ≠ β → 0 < (r-β)*R.D r
  lower : ∀ r ∈ Ioc 0 L.M, lo < L.Z r
  upper : ∀ r ∈ Ioc 0 R.M, R.Z r < hi
  anti : ∀ r ∈ Ioc 0 L.M, ∀ s ∈ Ioc 0 L.M, r < s →
    (L.Z r ∈ Ioo lo hi ∨ L.Z s ∈ Ioo lo hi) → L.Z s < L.Z r
  mono : ∀ r ∈ Ioc 0 R.M, ∀ s ∈ Ioc 0 R.M, r < s →
    (R.Z r ∈ Ioo lo hi ∨ R.Z s ∈ Ioo lo hi) → R.Z r < R.Z s

open Cherkas Levels Balance

variable {f : Field} {a e M N r s : ℝ}

theorem product_sign (he : e ≠ 0) (hr : 0 < r) (hs : 0 < s) :
    0 < (atRadius a e r-a)*(atRadius a e s-a) := by
  convert mul_pos (sq_pos_of_ne_zero he) (mul_pos hr hs) using 1
  unfold atRadius
  ring

theorem left_of (h : 0 < r) (d : Aim f a) : δ f a * (atRadius a (-δ f a) r-a) < 0 := by
  rw [atRadius,add_sub_cancel_left,neg_mul,mul_neg,←mul_assoc]
  exact neg_neg_of_pos (mul_pos (mul_self_pos.mpr d.dir) h)

theorem right_of (h : 0 < r) (d : Aim f a) : 0 < δ f a * (atRadius a (δ f a) r-a) := by
  rw [atRadius,add_sub_cancel_left,←mul_assoc]
  exact mul_pos (mul_self_pos.mpr d.dir) h

theorem facing (d : Aim f a) (l : Ray f a (-δ f a) M) (r : Ray f a (δ f a) N) :
    ∃ β, Facing l.wing r.wing (bottom f) (top f) β := by
  obtain ⟨b,_,hb,_,hs⟩ := d.damping_point
  let β := (b-a)/δ f a
  have hp : 0 < β := div_pos_iff.mpr (mul_pos_iff.mp ((mul_comm _ _).trans_gt hb))
  have he : δ f a * β = b-a := mul_div_cancel₀ _ d.dir
  have hj : atZero f ≠ atInfinity f := (sub_ne_zero.mp d.chosen.distinct).symm
  have hc : bottom f < top f := by
    rcases hj.lt_or_gt with h|h
    · exact (min_le_left _ _).trans_lt (h.trans_le (le_max_right _ _))
    · exact (min_le_right _ _).trans_lt (h.trans_le (le_max_left _ _))
  refine ⟨β,neg_pos.mpr d.negative,d.bot_pos,hc,hp,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    let x := atRadius a (-δ f a) t
    have hn : δ f a * (x-b) < 0 := by
      have hz := mul_nonneg (sq_nonneg (δ f a)) ht.1
      unfold x atRadius
      linarith only [hb,hz]
    have hv := hs _ (l.side ht) (sub_ne_zero.mp (right_ne_zero_of_mul hn.ne))
    change 0 < -(damp f x * -δ f a)
    apply pos_of_mul_pos_left _ (sq_nonneg (x-b))
    convert mul_pos_of_neg_of_neg hn hv using 1
    ring
  · intro t ht hn
    let x := atRadius a (δ f a) t
    have hv : x-b = δ f a*(t-β) := by unfold x atRadius; rw [mul_sub,he]; ring
    have hx : x ≠ b := sub_ne_zero.mp (hv.symm ▸ mul_ne_zero d.dir (sub_ne_zero.mpr hn))
    have hw := hs _ (r.side ht) hx
    rw [hv] at hw
    change 0 < (t-β)* -(damp f x * δ f a)
    linarith only [hw]
  · exact fun _ ht => d.lower (l.side (Ioc_subset_Icc_self ht)) (left_of ht.1 d)
  · exact fun _ ht => d.upper (r.side (Ioc_subset_Icc_self ht)) (right_of ht.1 d)
  · intro t ht v hv h hmid
    refine d.ordered (l.side (Ioc_subset_Icc_self hv)) (l.side (Ioc_subset_Icc_self ht))
      (product_sign l.ne hv.1 ht.1) ?_ hmid.symm
    convert mul_pos (sq_pos_of_ne_zero d.dir) (sub_pos.mpr h) using 1
    unfold atRadius
    ring
  · intro t ht v hv h hmid
    refine d.ordered (r.side (Ioc_subset_Icc_self ht)) (r.side (Ioc_subset_Icc_self hv))
      (product_sign r.ne ht.1 hv.1) ?_ hmid
    convert mul_pos (sq_pos_of_ne_zero d.dir) (sub_pos.mpr h) using 1
    unfold atRadius
    ring

end Comparison
end PositiveCycles
