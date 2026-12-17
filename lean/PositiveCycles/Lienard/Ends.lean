/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Sweep

/-! # Vertical chords on the two ends of a pair of nested arcs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

namespace Arc.Nested

variable {L : Side} {f g : Arc L} {k t s : ℝ} (h : f.Nested g)

include h in
theorem vertical_drop (ht : t ∈ Ioo f.a f.b) (hs : s ∈ Icc g.a g.b)
    (he : g.x s = f.x t) (hx : f.x t < k) (hk : k ∈ Ioo 0 L.u) (hc : f.c = L.p k)
    (hn : g.r s * (L.A (g.x s) - exp (g.z s)) ≠ 0) : f.Drops g f.x g.x t s := by
  have hz : f.z t ≠ g.z s := fun hh =>
    (h.order t (Ioo_subset_Icc_self ht) s hs hh).ne he.symm
  have hq : L.σ * f.Q t < 0 := by
    rw [Q,hc]
    exact L.q_left (f.strip _ ht) hk hx
  exact ⟨_,_,f.dx t,g.dx s,hn,fun e _ => f.vertical g hq he hz e⟩

include h in
theorem start_drop (y : f.Cut k) (w : g.Cut k) (hc : f.c = L.p k) :
    f.P g y.i w.i < f.P g f.a g.a := by
  have hf : Icc f.a y.i ⊆ Icc f.a f.b := Icc_subset_Icc_right y.imem.2.le
  have hg : Icc g.a w.i ⊆ Icc g.a g.b := Icc_subset_Icc_right w.imem.2.le
  have hm := y.turn.up.mono (Icc_subset_Icc_right y.early.2.le)
  have hm' := w.turn.up.mono (Icc_subset_Icc_right w.early.2.le)
  have he := g.start.trans f.start.symm
  have he' := w.low.trans y.low.symm
  refine f.sweep g y.early.1 hf hg f.cx.continuousOn g.cx.continuousOn hm'.injOn ?_
    (left_mem_Icc.mpr w.early.1.le) he (right_mem_Icc.mpr w.early.1.le) he' ?_
  · intro t ht
    apply intermediate_value_Icc w.early.1.le g.cx.continuousOn
    rw [he,he']
    exact ⟨hm.monotoneOn (left_mem_Icc.mpr y.early.1.le) ht ht.1,
      hm.monotoneOn ht (right_mem_Icc.mpr y.early.1.le) ht.2⟩
  intro t ht s hs hst
  exact h.vertical_drop (sub_open hf ht) (hg hs) hst (y.before ⟨ht.1.le,ht.2⟩)
    y.active hc (w.turn.left ⟨hs.1,hs.2.trans_lt w.early.2⟩).ne'

include h in
theorem finish_drop (y : f.Cut k) (w : g.Cut k) (hc : f.c = L.p k) :
    f.P g f.b g.b < f.P g y.j w.j := by
  have hf : Icc y.j f.b ⊆ Icc f.a f.b := Icc_subset_Icc_left y.jmem.1.le
  have hg : Icc w.j g.b ⊆ Icc g.a g.b := Icc_subset_Icc_left w.jmem.1.le
  have hm := y.turn.down.mono (Icc_subset_Icc_left y.late.1.le)
  have hm' := w.turn.down.mono (Icc_subset_Icc_left w.late.1.le)
  have he := w.high.trans y.high.symm
  have he' := g.finish.trans f.finish.symm
  refine f.sweep g y.late.2 hf hg f.cx.continuousOn g.cx.continuousOn hm'.injOn ?_
    (left_mem_Icc.mpr w.late.2.le) he (right_mem_Icc.mpr w.late.2.le) he' ?_
  · intro t ht
    apply intermediate_value_Icc' w.late.2.le g.cx.continuousOn
    rw [he,he']
    exact ⟨hm.antitoneOn ht (right_mem_Icc.mpr y.late.2.le) ht.2,
      hm.antitoneOn (left_mem_Icc.mpr y.late.2.le) ht ht.1⟩
  intro t ht s hs hst
  exact h.vertical_drop (sub_open hf ht) (hg hs) hst (y.after ⟨ht.1,ht.2.le⟩)
    y.active hc (w.turn.right ⟨w.late.1.trans_le hs.1,hs.2⟩).ne

end Arc.Nested

end Lienard
end PositiveCycles
