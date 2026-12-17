/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The smaller coefficient gives smaller upper increments at equal turns -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

variable {I J i j m' n n' : ℝ} {l r : ℝ → ℝ}
  {L : Family l T I} {R : Family r T J}

structure Coupled (L : Family l T I) (R : Family r T J) : Prop where
  pos : 0 < T
  le : ∀ t ∈ Icc T I, t ≤ J → r t ≤ l t
  ratio : AntitoneOn (fun t => r t / t) (Icc T J)

namespace Coupled

variable (d : Coupled L R)
include d

theorem up_le (hm : T < m) (hI : m ≤ I) (hJ : m ≤ J) (ht : t ∈ Icc T m) :
    R.up m t ≤ L.up m t :=
  wing_le (R.curve _ ⟨hm,hJ⟩).up (L.curve _ ⟨hm,hI⟩).up le_rfl
    (fun x hx => d.le x ⟨hx.1,hx.2.trans hI⟩ (hx.2.trans hJ)) L.toStrip hI ht

theorem increment (hm : T < m) (h : m < n) (hI : n ≤ I) (hJ : n ≤ J) :
    R.u0 n - R.u0 m ≤ L.u0 n - L.u0 m := by
  let U : Jump l T I := ⟨L,m,n,hm,h,hI⟩
  let V : Jump r T J := ⟨R,m,n,hm,h,hJ⟩
  have he : V.D m ≤ U.D m := by
    have hl := L.curve _ (show m ∈ Ioc T I from ⟨hm,h.le.trans hI⟩)
    have hr := R.curve _ (show m ∈ Ioc T J from ⟨hm,h.le.trans hJ⟩)
    change half (R.up n) m - half (R.up m) m ≤ half (L.up n) m - half (L.up m) m
    rw [hl.up.end_half,hr.up.end_half,sub_zero,sub_zero]
    have ht : m ∈ Icc T n := ⟨hm.le,h.le⟩
    exact (half_le ((R.curve _ V.hj).up.nonneg ht) ((L.curve _ U.hj).up.nonneg ht)).mpr
      (d.up_le (hm.trans h) hI hJ ht)
  have hi : MonotoneOn (fun x => log (V.D x)-log (U.D x)) (Icc T m) := by
    apply inc (V.cd.sub U.cd)
    intro x hx
    refine ⟨_,sub_nonneg.mpr ?_,(V.dd hx).sub (U.dd hx)⟩
    have h₁ := d.up_le hm (h.le.trans hI) (h.le.trans hJ) (Ioo_subset_Icc_self hx)
    have h₂ := d.up_le (hm.trans h) hI hJ ⟨hx.1.le,(hx.2.trans h).le⟩
    exact div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (add_pos ((R.curve _ V.hj).pu x ⟨hx.1.le,hx.2.trans h⟩)
        ((R.curve _ V.hi).pu x (Ioo_subset_Ico_self hx))) (add_le_add h₂ h₁)
  have ha := hi (left_mem_Icc.mpr hm.le) (right_mem_Icc.mpr hm.le) hm.le
  have hb := Real.log_le_log (V.dp (right_mem_Icc.mpr hm.le)) he
  apply (Real.log_le_log_iff (V.dp (left_mem_Icc.mpr hm.le)) (U.dp (left_mem_Icc.mpr hm.le))).mp
  linarith only [ha,hb]

theorem match_order (hij : i < j) (hi : T < i) (hm : m ∈ Icc i I) (hn : n ∈ Icc j J)
    (he : L.u0 m-L.u0 i = R.u0 n-R.u0 j) : m < n := by
  by_contra! h
  have hj := hi.trans hij
  have hni := h.trans hm.2
  have hl := L.mono_u (show i ∈ Ioc T I from ⟨hi,hm.1.trans hm.2⟩)
    (show j ∈ Ioc T I from ⟨hj,hn.1.trans hni⟩) hij
  have hu := L.mono_u.monotoneOn (show n ∈ Ioc T I from ⟨hj.trans_le hn.1,hni⟩)
    (show m ∈ Ioc T I from ⟨hi.trans_le hm.1,hm.2⟩) h
  rcases hn.1.eq_or_lt with h'|h'
  · rw [h'] at hl he
    linarith
  linarith only [hl,hu,he,d.increment hj h' hni hn.2]

end Coupled

end Turns
end PositiveCycles
