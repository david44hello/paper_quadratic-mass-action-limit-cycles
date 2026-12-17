/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SignChange.Signs
import Mathlib.Tactic.Linarith

/-! # Opposite endpoint signs force an isolated zero with opposite one-sided signs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace SignChange

theorem between {D : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (ha : AnalyticOnNhd ℝ D (Icc a b)) (hs : D a * D b < 0) :
    ∃ s ∈ Ioo a b, Changes D s := by
  let N := {t | D t < 0}
  let P := {t | 0 < D t}
  have hn : D a ≠ 0 := left_ne_zero_of_mul hs.ne
  have hp : D b ≠ 0 := right_ne_zero_of_mul hs.ne
  have inside (s) (hm : s ∈ Icc a b) (hz : D s = 0) : s ∈ Ioo a b :=
    ⟨hm.1.lt_of_ne fun h => hn (h.symm ▸ hz),hm.2.lt_of_ne fun h => hp (h ▸ hz)⟩
  have cover : Icc a b ⊆ closure N ∪ closure P := by
    intro s hm
    rw [← closure_union]
    by_cases hz : D s = 0
    · have hi := isolated_of_analytic ha hn (inside _ hm hz) hz
      apply mem_closure_of_tendsto (tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] s ≤ 𝓝 s))
      exact hi.2.mono fun t ht => ht.lt_or_gt
    exact subset_closure (show s ∈ N ∪ P from lt_or_gt_of_ne hz)
  have hmeet : (Icc a b ∩ closure N).Nonempty ∧ (Icc a b ∩ closure P).Nonempty := by
    rcases mul_neg_iff.mp hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨⟨b,right_mem_Icc.mpr hab.le,subset_closure h₂⟩,
        ⟨a,left_mem_Icc.mpr hab.le,subset_closure h₁⟩⟩
    · exact ⟨⟨a,left_mem_Icc.mpr hab.le,subset_closure h₁⟩,
        ⟨b,right_mem_Icc.mpr hab.le,subset_closure h₂⟩⟩
  obtain ⟨s,hm,hN,hP⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    isClosed_closure isClosed_closure cover hmeet.1 hmeet.2
  have hneg : ∃ᶠ t in 𝓝 s, D t < 0 := mem_closure_iff_frequently.mp hN
  have hpos : ∃ᶠ t in 𝓝 s, 0 < D t := mem_closure_iff_frequently.mp hP
  have hc := (ha s hm).continuousAt
  have hz : D s = 0 := by
    rcases lt_trichotomy (D s) 0 with h|h|h
    · obtain ⟨_,h₁,h₂⟩ := (hpos.and_eventually (hc.eventually (gt_mem_nhds h))).exists
      exact (h₁.not_ge (le_of_lt h₂)).elim
    · exact h
    obtain ⟨_,h₁,h₂⟩ := (hneg.and_eventually (hc.eventually (lt_mem_nhds h))).exists
    exact (h₁.not_ge (le_of_lt h₂)).elim
  have hi := inside s hm hz
  obtain ⟨n,_,_,hev,hod⟩ := order (ha s hm) (isolated_of_analytic ha hn hi hz)
  refine ⟨s,hi,hod.mpr (Nat.not_even_iff_odd.mp ?_)⟩
  intro he
  obtain ⟨_,k,hk⟩ := hev.mpr he
  have hu := eventually_nhdsWithin_iff.mp hk
  obtain ⟨u,hu₁,hu₂⟩ := (hneg.and_eventually hu).exists
  obtain ⟨v,hv₁,hv₂⟩ := (hpos.and_eventually hu).exists
  have hku := hu₂ (show u ≠ s by intro h; rw [h,hz] at hu₁; exact lt_irrefl _ hu₁)
  have hkv := hv₂ (show v ≠ s by intro h; rw [h,hz] at hv₁; exact lt_irrefl _ hv₁)
  exact (mul_neg_of_neg_of_pos hu₁ hv₁).not_ge (same hku hkv).le

end SignChange
end PositiveCycles
