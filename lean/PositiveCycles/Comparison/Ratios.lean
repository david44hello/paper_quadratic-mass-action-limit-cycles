/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Order
import Mathlib.Tactic.Linarith

/-! # Reversing the ratio order at a negative potential difference -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Lienard
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}

namespace Wing

variable (W : Wing C)

def k (r : ℝ) := W.B r / W.D r

theorem k_pos (hr : r ∈ Ioc 0 W.M) (hd : 0 < W.D r) : 0 < W.k r :=
  div_pos (W.positive _ hr) hd

theorem k_eq (hr : r ∈ Ioc 0 W.M) (hd : 0 < W.D r) :
    W.Z r * W.k r = C + W.A r := by
  rw [k,← mul_div_assoc,W.coeff _ hr,mul_div_cancel_right₀ _ hd.ne']

end Wing

namespace Facing
variable (d : Facing L R lo hi β)
include d

theorem ratio_order (hr : r ∈ Ioc 0 L.M) (hs : s ∈ Ioc 0 R.M)
    (he : L.A r = R.A s) (hg : R.G s < L.G r) : L.Z r < R.Z s := by
  obtain ⟨u,hu,hu'⟩ := d.return_zero hs (he ▸ d.left_pos hr)
  by_contra! hn
  obtain ⟨c,hc,h₁,h₂⟩ := middle_between d.high (d.lower _ hr) (d.upper _ hs) hn
  have hx : L.test c 0 < L.test c r := by
    refine rise hr.1 ((L.ctest c).mono (Icc_subset_Icc_right hr.2)) ?_
    intro t ht
    have h : t ∈ Ioc 0 L.M := ⟨ht.1,ht.2.le.trans hr.2⟩
    exact ⟨_,mul_pos (sub_pos.mpr (d.left_before hc hr h₂ ht)) (L.positive _ h),L.dtest c h⟩
  have hy : R.test c s < R.test c u := by
    refine fall hu.2 ((R.ctest c).mono (Icc_subset_Icc (d.fold.trans hu.1).le hs.2)) ?_
    intro t ht
    have h₀ := (d.fold.trans hu.1).trans ht.1
    have h : t ∈ Ioc 0 R.M := ⟨h₀,ht.2.le.trans hs.2⟩
    exact ⟨_,mul_neg_of_neg_of_pos (sub_neg.mpr (d.right_before hc hs h₁ ⟨h₀,ht.2⟩))
      (R.positive _ h),R.dtest c h⟩
  have hgu := R.atG.symm.trans_lt (R.G_rises (left_mem_Icc.mpr R.bound.le)
    ⟨(d.fold.trans hu.1).le,hu.2.le.trans hs.2⟩ (d.fold.trans hu.1))
  have hp := d.low.trans hc.1
  rw [Wing.test,Wing.test,L.atA,L.atG,he] at hx
  rw [Wing.test,Wing.test,hu'] at hy
  linarith only [hx,hy,mul_lt_mul_of_pos_left hg hp,mul_pos hp hgu]

theorem k_order (hr : r ∈ Ioc 0 L.M) (hs : s ∈ Ioc 0 R.M)
    (he : L.A r = R.A s) (hg : R.G s < L.G r) : R.k s < L.k r := by
  have h₁ := d.left _ (Ioc_subset_Icc_self hr)
  have hb : β < s := lt_of_not_ge (fun h => (d.dip hs h).not_ge (he ▸ (d.left_pos hr).le))
  have h₂ := d.right_up (Ioc_subset_Icc_self hs) hb
  have hz := d.ratio_order hr hs he hg
  have ht := (d.low.trans (d.lower _ hr)).trans hz
  apply (mul_lt_mul_iff_right₀ ht).mp
  rw [R.k_eq hs h₂,← he,← L.k_eq hr h₁]
  exact mul_lt_mul_of_pos_right hz (L.k_pos hr h₁)

end Facing

end Comparison
end PositiveCycles
