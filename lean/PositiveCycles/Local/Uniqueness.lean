/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small
public import PositiveCycles.Crossings
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # A continuous displacement with only upward zeros has at most one zero -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

variable {I : Set ℝ} {a b : ℝ} {d : ℝ → ℝ}

theorem no_second_up (hi : I.OrdConnected) (hc : ContinuousOn d I)
    (hu : ∀ t ∈ I, d t = 0 → Slices.Up d t)
    (ha : a ∈ I) (hb : b ∈ I) (h : a < b) (he : d a = 0) (hf : d b = 0) : False := by
  obtain ⟨v,⟨hv,hav⟩,hvb⟩ := (((hu b hb hf).1.and
    ((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds)).and eventually_mem_nhdsWithin).exists
  change v < b at hvb
  have hsub : Icc a v ⊆ I := (Icc_subset_Icc_right hvb.le).trans (hi.out ha hb)
  have hs : IsClosed ({x | 0 ≤ d x} ∩ Icc a v) := by
    rw [inter_comm]
    exact (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hmem : v ∈ {x | 0 ≤ d x} := by
    refine hs.mem_of_ge_of_forall_exists_gt he.ge hav.le ?_
    rintro t ⟨(ht : 0 ≤ d t),hat,htv⟩
    have hp : ∀ᶠ y in 𝓝[>] t, 0 < d y := by
      have hti := hsub ⟨hat,htv.le⟩
      rcases ht.eq_or_lt with hh|hh
      · exact (hu t hti hh.symm).2
      have hm : I ∈ 𝓝[>] t := mem_of_superset (Ioc_mem_nhdsGT htv)
        (fun _ hy => hsub ⟨hat.trans hy.1.le,hy.2⟩)
      have hle : 𝓝[>] t ≤ 𝓝[I] t := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm)
      exact ((hc t hti).eventually (lt_mem_nhds hh)).filter_mono hle
    obtain ⟨y,hy,hty,hyv⟩ := (hp.and (eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds htv).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨y,hy.le,hty,hyv.le⟩
  exact hv.not_ge hmem

theorem unique_up (hi : I.OrdConnected) (hc : ContinuousOn d I)
    (hu : ∀ t ∈ I, d t = 0 → Slices.Up d t)
    (ha : a ∈ I) (hb : b ∈ I) (he : d a = 0) (hf : d b = 0) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (no_second_up hi hc hu ha hb h he hf).elim
  · exact h
  exact (no_second_up hi hc hu hb ha h hf he).elim

end Charts.Local
end PositiveCycles
