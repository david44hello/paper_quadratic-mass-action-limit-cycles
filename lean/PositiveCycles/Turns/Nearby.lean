/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Gain
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Matching short increments at any interior pair -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

variable {I J i j m' n n' : ℝ} {l r : ℝ → ℝ}
  {L : Family l T I} {R : Family r T J}

theorem nearby_limit {P : ℝ → Prop} (hm : m < M) (hp : ∀ᶠ t in 𝓝 m, P t) :
    ∃ q ∈ Ioc m M, ∀ x ∈ Ioc m q, P x := by
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hp.filter_mono nhdsWithin_le_nhds)
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min hm hb)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq'
  exact ⟨q,⟨hq,h₁.le⟩,fun _ hx => h ⟨hx.1,hx.2.trans_lt h₂⟩⟩

theorem shot (L : Family l T I) (hm : T < m) (hq : m < i) (hi : i ≤ I)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ L.u0 i-L.u0 m) :
    ∃ x ∈ Ioc m i, L.u0 x - L.u0 m = δ := by
  have hc := L.cu.mono (show Icc m i ⊆ Ioc T I from
    fun _ hx => ⟨hm.trans_le hx.1,hx.2.trans hi⟩)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hq.le hc
    (show δ + L.u0 m ∈ Icc (L.u0 m) (L.u0 i) from
      ⟨le_add_of_nonneg_left hd.le,add_le_of_le_sub_right hu⟩)
  have hh : L.u0 x - L.u0 m = δ := sub_eq_iff_eq_add.mpr he
  exact ⟨x,⟨hx.1.lt_of_ne (fun e => hd.ne' (by rw [← hh,← e,sub_self])),hx.2⟩,hh⟩

theorem matched (L : Family l T I) (R : Family r T J) {P Q : ℝ → Prop}
    (hm : m ∈ Ioo T I) (hn : n ∈ Ioo T J)
    (hP : ∀ᶠ x in 𝓝 m, P x) (hQ : ∀ᶠ x in 𝓝 n, Q x) :
    ∃ m' ∈ Ioc m I, ∃ n' ∈ Ioc n J, P m' ∧ Q n' ∧
      L.u0 m'-L.u0 m = R.u0 n'-R.u0 n := by
  obtain ⟨i,hi,hi'⟩ := nearby_limit hm.2 hP
  obtain ⟨j,hj,hj'⟩ := nearby_limit hn.2 hQ
  have hu := L.mono_u (Ioo_subset_Ioc_self hm) ⟨hm.1.trans hi.1,hi.2⟩ hi.1
  have hv := R.mono_u (Ioo_subset_Ioc_self hn) ⟨hn.1.trans hj.1,hj.2⟩ hj.1
  have hp := lt_min (sub_pos.mpr hu) (sub_pos.mpr hv)
  obtain ⟨x,hx,he⟩ := shot L hm.1 hi.1 hi.2 hp (min_le_left _ _)
  obtain ⟨y,hy,he'⟩ := shot R hn.1 hj.1 hj.2 hp (min_le_right _ _)
  exact ⟨x,⟨hx.1,hx.2.trans hi.2⟩,y,⟨hy.1,hy.2.trans hj.2⟩,
    hi' _ hx,hj' _ hy,he.trans he'.symm⟩

end Turns
end PositiveCycles
