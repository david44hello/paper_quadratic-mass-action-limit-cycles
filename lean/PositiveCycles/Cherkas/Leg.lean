/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Branch
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! # Assembling the legs adjacent to the extreme heights -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

namespace Loop

variable {f : Field} {a s u v : ℝ} {C : Orbit} (g : Loop f a s C)

theorem leg (huv : u < v) (hu : g.x u = a) (hv : g.x v = a)
    (hp : ∀ t ∈ Ioo u v, 0 < g.width t) :
    ∃ x, Branch f a s C (g.y u) (g.y v) x := by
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
    ∃ h x, Branch f a s C (g.y u) h x := by
  obtain ⟨hx,hy⟩ := g.lowest h
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (g.up hx hy).2
  obtain ⟨b,hub,hb,hpos⟩ := Lienard.Pairing.next_zero g.cw g.pw g.period
    (g.zero hx) hc (fun _ ht => hc' ht)
  exact ⟨_,g.leg hub hx (g.axis hb) hpos⟩

theorem to_high (h : ∀ t, g.y t ≤ g.y v) :
    ∃ l x, Branch f a s C l (g.y v) x := by
  obtain ⟨hx,hy⟩ := g.highest h
  obtain ⟨c,hc,hc'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (g.down hx hy).1
  have hc₁ : 0-v < 0-c := sub_lt_sub_left hc 0
  obtain ⟨b,hb,he,hp⟩ := Lienard.Pairing.next_zero (x := fun t => g.width (0-t))
    (g.cw.comp (continuous_const.sub continuous_id)) (g.pw.const_sub 0) g.period
    (by simpa using g.zero hx : g.width (0-(0-v)) = 0) hc₁
    (fun t ht => neg_neg_iff_pos.mp (hc' (show 0-t ∈ Ioo c v from
      ⟨by linarith [ht.2],by linarith [ht.1]⟩)))
  have hpos (t : ℝ) (ht : t ∈ Ioo (0-b) v) : 0 < g.width t := by
    simpa using hp (0-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  exact ⟨_,g.leg (u := 0-b) (v := v) (by linarith) (g.axis he) hx hpos⟩

end Loop

end Cherkas
end PositiveCycles
