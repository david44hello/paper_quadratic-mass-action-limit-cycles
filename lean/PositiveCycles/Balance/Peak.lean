/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Weight
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-! # A signed interior extremum from the behavior near the two ends -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Balance

open Lienard

variable {D d : ℝ → ℝ} {l h : ℝ}

theorem interior_peak (hc : ContinuousOn D (Icc l h))
    (hd : ∀ t ∈ Ioo l h, HasDerivAt D (d t) t) (hl : D l = 0) (hh : D h = 0)
    (hp : ∃ y ∈ Icc l h, 0 < D y) : ∃ y ∈ Ioo l h, d y = 0 ∧ 0 < D y := by
  obtain ⟨x,hx,hp⟩ := hp
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hc
  have hpos := hp.trans_le (hm hx)
  have ht : y ∈ Ioo l h := ⟨hy.1.lt_of_ne (by rintro rfl; exact hpos.ne' hl),
    hy.2.lt_of_ne (by rintro rfl; exact hpos.ne' hh)⟩
  have hmax : IsLocalMax D y := hm.isLocalMax (Icc_mem_nhds ht.1 ht.2)
  exact ⟨y,ht,hmax.hasDerivAt_eq_zero (hd _ ht),hpos⟩

theorem peak (hlt : l < h) (hc : ContinuousOn D (Icc l h))
    (hd : ∀ t ∈ Ioo l h, HasDerivAt D (d t) t) (hl : D l = 0) (hh : D h = 0)
    (hs : (∀ᶠ t in 𝓝[>] l, 0 < d t) ∨ (∀ᶠ t in 𝓝[<] h, d t < 0)) :
    ∃ y ∈ Ioo l h, d y = 0 ∧ 0 < D y := by
  apply interior_peak hc hd hl hh
  rcases hs with h₁|h₂
  · obtain ⟨r,hr,hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₁
    let v := min r h
    have hv : l < v := lt_min hr hlt
    have hs' : Icc l v ⊆ Icc l h := Icc_subset_Icc_right (min_le_right r h)
    refine ⟨v,⟨hv.le,min_le_right _ _⟩,?_⟩
    rw [← hl]
    exact rise hv (hc.mono hs') fun t ht =>
      ⟨_,hpos ⟨ht.1,ht.2.trans_le (min_le_left r h)⟩,
        hd t ⟨ht.1,ht.2.trans_le (min_le_right r h)⟩⟩
  · obtain ⟨r,hr,hneg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h₂
    let v := max r l
    have hv : v < h := max_lt hr hlt
    have hs' : Icc v h ⊆ Icc l h := Icc_subset_Icc_left (le_max_right r l)
    refine ⟨v,⟨le_max_right _ _,hv.le⟩,?_⟩
    rw [← hh]
    exact fall hv (hc.mono hs') fun t ht =>
      ⟨_,hneg ⟨(le_max_left r l).trans_lt ht.1,ht.2⟩,
        hd t ⟨(le_max_right r l).trans_lt ht.1,ht.2⟩⟩

end Balance
end PositiveCycles
