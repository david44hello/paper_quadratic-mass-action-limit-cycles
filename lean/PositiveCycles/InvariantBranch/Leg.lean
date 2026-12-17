/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Journey
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inverting the increasing heights adjoining the extrema -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison

namespace Journey

variable {W : Wing 0} {S : Orbit} {u v t : ℝ} (g : Journey W S)

theorem branch (huv : u < v) (hu : g.x u = 0) (hv : g.x v = 0)
    (hl : g.y u < 0) (hh : 0 < g.y v)
    (hp : ∀ t ∈ Ioo u v, 0 < g.x t) :
    ∃ x, Branch W S (g.y u) (g.y v) x := by
  let τ := Function.invFunOn g.y (Icc u v)
  have hm := g.mono hp
  have hc : ContinuousOn τ (Icc (g.y u) (g.y v)) := Cherkas.inverse_cont g.cy hm huv
  have spec (y) (hy : y ∈ Icc (g.y u) (g.y v)) : τ y ∈ Icc u v ∧ g.y (τ y) = y := by
    have h := intermediate_value_Icc huv.le g.cy.continuousOn hy
    exact ⟨Function.invFunOn_mem h,Function.invFunOn_eq h⟩
  have inner (y) (hy : y ∈ Ioo (g.y u) (g.y v)) : τ y ∈ Ioo u v := by
    obtain ⟨ht,he⟩ := spec y (Ioo_subset_Icc_self hy)
    exact ⟨(hm.lt_iff_lt (left_mem_Icc.mpr huv.le) ht).mp (hy.1.trans_eq he.symm),
      (hm.lt_iff_lt ht (right_mem_Icc.mpr huv.le)).mp (he.trans_lt hy.2)⟩
  refine ⟨g.x ∘ τ,⟨⟨by simpa using hl,by simpa using hh,g.cx.comp_continuousOn hc,?_,?_,
    fun y hy => ⟨hp _ (inner y hy),g.bound _⟩,?_⟩,?_⟩⟩
  · exact (congrArg g.x (hm.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr huv.le))).trans hu
  · exact (congrArg g.x (hm.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr huv.le))).trans hv
  · intro y hy
    have hn := g.rising (hp _ (inner y hy))
    have hmem := Icc_mem_nhds hy.1 hy.2
    have hi := (g.dy (τ y)).of_local_left_inverse (hc.continuousAt hmem) hn.ne'
      (eventually_of_mem hmem fun b hb => (spec b hb).2)
    have hs := (g.positive (τ y)).ne'
    have hf := right_ne_zero_of_mul hn.ne'
    convert (g.dx (τ y)).comp y hi using 1
    rw [(spec y (Ioo_subset_Icc_self hy)).2]
    simp only [Function.comp_apply]
    field_simp
    ring
  · intro y hy
    have h := g.path (τ y)
    rwa [(spec y hy).2] at h

theorem leg (huv : u < v) (hu : g.x u = 0) (hv : g.x v = 0)
    (hp : ∀ t ∈ Ioo u v, 0 < g.x t) :
    ∃ x, Branch W S (g.y u) (g.y v) x := by
  apply g.branch huv hu hv _ _ hp
  · apply (g.regular u hu).lt_or_gt.resolve_right
    intro hy
    obtain ⟨t,ht,ht'⟩ := ((g.down hu hy).2.and
      ((eventually_lt_nhds huv).filter_mono nhdsWithin_le_nhds)).and
      eventually_mem_nhdsWithin |>.exists
    exact (hp t ⟨ht',ht.2⟩).not_gt (neg_pos.mp ht.1)
  · apply (g.regular v hv).lt_or_gt.resolve_left
    intro hy
    obtain ⟨t,ht,ht'⟩ := ((g.up hv hy).1.and
      ((eventually_gt_nhds huv).filter_mono nhdsWithin_le_nhds)).and
      eventually_mem_nhdsWithin |>.exists
    exact (hp t ⟨ht.2,ht'⟩).not_gt ht.1

theorem from_low (h : ∀ t, g.y u ≤ g.y t) :
    ∃ h x, Branch W S (g.y u) h x := by
  obtain ⟨hx,hy⟩ := g.lowest h
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (g.up hx hy).2
  obtain ⟨b,hub,hb,hpos⟩ := Lienard.Pairing.next_zero g.cx g.px g.period
    hx hc (fun _ ht => hc' ht)
  exact ⟨_,g.leg hub hx hb hpos⟩

theorem to_high (h : ∀ t, g.y t ≤ g.y v) :
    ∃ l x, Branch W S l (g.y v) x := by
  obtain ⟨hx,hy⟩ := g.highest h
  obtain ⟨c,hc,hc'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (g.down hx hy).1
  have hc₁ : 0-v < 0-c := sub_lt_sub_left hc 0
  obtain ⟨b,hb,he,hp⟩ := Lienard.Pairing.next_zero (x := fun t => g.x (0-t))
    (g.cx.comp (continuous_const.sub continuous_id)) (g.px.const_sub 0) g.period
    (by simpa using hx : g.x (0-(0-v)) = 0) hc₁
    (fun t ht => neg_neg_iff_pos.mp (hc' (show 0-t ∈ Ioo c v from
      ⟨by linarith [ht.2],by linarith [ht.1]⟩)))
  have hpos (t : ℝ) (ht : t ∈ Ioo (0-b) v) : 0 < g.x t := by
    simpa using hp (0-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  exact ⟨_,g.leg (u := 0-b) (v := v) (by linarith) he hx hpos⟩
end Journey

end InvariantBranch
end PositiveCycles
