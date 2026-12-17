/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Meeting
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! # A common level separates the ratios before the cut -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Lienard
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}

namespace Wing

variable (W : Wing C)

theorem G_rises : StrictMonoOn W.G (Icc 0 W.M) := by
  intro u hu v hv h
  have hs := Icc_subset_Icc hu.1 hv.2
  refine rise h (W.cG.mono hs) ?_
  intro r hr
  exact ⟨_,W.positive _ ⟨hu.1.trans_lt hr.1,(hs (Ioo_subset_Icc_self hr)).2⟩,
    W.dG r (hs (Ioo_subset_Icc_self hr))⟩

def test (c r : ℝ) := (C + W.A r)^2/2 - c*W.G r

theorem ctest (c : ℝ) : ContinuousOn (W.test c) (Icc 0 W.M) :=
  (((continuousOn_const.add W.cA).pow 2).div_const 2).sub (continuousOn_const.mul W.cG)

theorem dtest (c : ℝ) (hr : r ∈ Ioc 0 W.M) :
    HasDerivAt (W.test c) ((W.Z r-c)*W.B r) r := by
  have h := Ioc_subset_Icc_self hr
  convert! ((((W.dA r h).const_add C).pow 2).div_const 2).sub ((W.dG r h).const_mul c) using 1
  rw [sub_mul,W.coeff _ hr]
  norm_num
  ring

end Wing

theorem middle_between {a b : ℝ} (hlt : lo < hi) (ha : lo < a) (hb : b < hi) (h : b ≤ a) :
    ∃ c ∈ Ioo lo hi, b ≤ c ∧ c ≤ a := by
  rcases lt_or_ge a hi with hh|hh
  · exact ⟨a,⟨ha,hh⟩,h,le_rfl⟩
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hlt hb)
  exact ⟨c,⟨(le_max_left _ _).trans_lt hc,hc'⟩,(le_max_right _ _).trans hc.le,hc'.le.trans hh⟩

namespace Facing
variable (d : Facing L R lo hi β)
include d

theorem left_strict : StrictMonoOn L.A (Icc 0 L.M) := by
  intro u hu v hv h
  have hs := Icc_subset_Icc hu.1 hv.2
  refine rise h (L.cA.mono hs) ?_
  intro t ht
  have ht' := hs (Ioo_subset_Icc_self ht)
  exact ⟨_,d.left _ ht',L.dA _ ht'⟩

theorem dip_strict : StrictAntiOn R.A (Icc 0 (min β R.M)) := by
  intro u hu v hv h
  obtain ⟨hβ,hv'⟩ := le_min_iff.mp hv.2
  have hs := Icc_subset_Icc hu.1 hv'
  refine fall h (R.cA.mono hs) ?_
  intro t ht
  have ht' := hs (Ioo_subset_Icc_self ht)
  exact ⟨_,d.right_down ht' (ht.2.trans_le hβ),R.dA _ ht'⟩

theorem right_strict : StrictMonoOn R.A (Icc β R.M) := by
  intro u hu v hv h
  have hs := Icc_subset_Icc (d.fold.le.trans hu.1) hv.2
  refine rise h (R.cA.mono hs) ?_
  intro t ht
  have ht' := hs (Ioo_subset_Icc_self ht)
  exact ⟨_,d.right_up ht' (hu.1.trans_lt ht.1),R.dA _ ht'⟩

theorem return_zero (hs : s ∈ Ioc 0 R.M) (ha : 0 < R.A s) :
    ∃ u ∈ Ioo β s, R.A u = 0 := by
  have hb : β < s := lt_of_not_ge (fun h => ha.not_ge (d.dip hs h).le)
  have hn := d.dip (r := β) ⟨d.fold,hb.le.trans hs.2⟩ le_rfl
  exact intermediate_value_Ioo hb.le (R.cA.mono (Icc_subset_Icc d.fold.le hs.2)) ⟨hn,ha⟩

theorem left_before {c : ℝ} (hc : c ∈ Ioo lo hi)
    (hr : r ∈ Ioc 0 L.M) (he : c ≤ L.Z r) (ht : t ∈ Ioo 0 r) : c < L.Z t := by
  have hm : t ∈ Ioc 0 L.M := ⟨ht.1,ht.2.le.trans hr.2⟩
  by_contra! hn
  have hi' : L.Z t ∈ Ioo lo hi := ⟨d.lower _ hm,hn.trans_lt hc.2⟩
  exact (d.anti _ hm _ hr ht.2 (.inl hi')).not_ge (hn.trans he)

theorem right_before {c : ℝ} (hc : c ∈ Ioo lo hi)
    (hs : s ∈ Ioc 0 R.M) (he : R.Z s ≤ c) (ht : t ∈ Ioo 0 s) : R.Z t < c := by
  have hm : t ∈ Ioc 0 R.M := ⟨ht.1,ht.2.le.trans hs.2⟩
  by_contra! hn
  have hi' : R.Z t ∈ Ioo lo hi := ⟨hc.1.trans_le hn,d.upper _ hm⟩
  exact (d.mono _ hm _ hs ht.2 (.inl hi')).not_ge (he.trans hn)

end Facing

end Comparison
end PositiveCycles
