/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Ends
import Mathlib.Tactic.Linarith

/-! # Matching the two arcs at the same height -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

namespace Arc
variable {L : Side} {f g : Arc L} {k t s a b : ℝ}

namespace Nested
variable (h : f.Nested g)

include h in
theorem lift_height (ht : t ∈ Icc f.a f.b) :
    ∃ s ∈ Ioo g.a g.b, g.z s = f.z t ∧ f.x t < g.x s := by
  have hl := h.low.trans_le (f.increasing.monotoneOn (left_mem_Icc.mpr f.length.le) ht ht.1)
  have hu := (f.increasing.monotoneOn ht (right_mem_Icc.mpr f.length.le) ht.2).trans_lt h.high
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc g.length.le g.cz.continuousOn
    (mem_Icc.mpr ⟨hl.le,hu.le⟩)
  refine ⟨s,⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩,he,h.order _ ht _ hs he.symm⟩
  · intro ha; exact hl.ne (ha.symm ▸ he)
  · intro hb; exact hu.ne' (hb ▸ he)

include h in
theorem outer_cut (y : f.Cut k) : Nonempty (g.Cut k) := by
  obtain ⟨s,hs,_,hx⟩ := h.lift_height (Ioo_subset_Icc_self y.imem)
  rw [y.low] at hx
  exact g.cut y.active.1 ⟨s,hs,hx⟩

include h in
theorem horizontal_drop (y : f.Cut k) (w : g.Cut k)
    (ha : a ∈ Ioo w.i w.j) (hb : b ∈ Ioo w.i w.j)
    (he : g.z a = f.z y.i) (he' : g.z b = f.z y.j) :
    f.P g y.j b < f.P g y.i a := by
  have hm := g.increasing.mono w.middle_sub
  refine f.sweep g y.span y.middle_sub w.middle_sub
    f.cz.continuousOn g.cz.continuousOn hm.injOn ?_
    (Ioo_subset_Icc_self ha) he (Ioo_subset_Icc_self hb) he' ?_
  · intro t ht
    have hk : k ≤ f.x t := by
      rcases ht.1.eq_or_lt with h₁|h₁
      · rw [← h₁,y.low]
      rcases ht.2.eq_or_lt with h₂|h₂
      · rw [h₂,y.high]
      exact (y.middle ⟨h₁,h₂⟩).le
    obtain ⟨s,hs,hz,hx⟩ := h.lift_height (y.middle_sub ht)
    exact ⟨s,Ioo_subset_Icc_self ((w.middle_iff (Ioo_subset_Icc_self hs)).mp
      (hk.trans_lt hx)),hz⟩
  intro t ht s hs hst
  have ht' := y.mid_in (Ioo_subset_Icc_self ht)
  have hs' := w.mid_in hs
  have hx := h.order t (Ioo_subset_Icc_self ht') s (Ioo_subset_Icc_self hs') hst.symm
  exact ⟨_,_,f.dz _,g.dz _,(mul_pos (g.speed _) (L.pos _ (g.strip _ hs'))).ne',
    fun _ h' => f.horizontal g ht' hs' hx hst h'⟩

end Nested

theorem jump (w : g.Cut k) (ht : t ∈ Ioo f.a f.b) (hkt : f.x t = k)
    (hc : f.c = L.p k) (hab : a < b) (ha : w.i ≤ a) (hb : b ≤ w.j) :
    f.P g t b < f.P g t a := by
  have hi : Icc a b ⊆ Icc w.i w.j := Icc_subset_Icc ha hb
  have hd (s : ℝ) (hs : s ∈ Icc a b) :=
    f.P_fixed g (Ioo_subset_Icc_self ht) (w.middle_sub (hi hs))
  refine fall hab (fun s hs => (hd s hs).continuousAt.continuousWithinAt) ?_
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  have hx := w.middle (sub_open hi hs)
  rw [← hkt] at hc hx
  exact ⟨_,f.junction g ht (w.mid_in (hi hs')) hc hx.ne,hd s hs'⟩

namespace Nested
variable (h : f.Nested g)
include h

theorem total_drop (y : f.Cut k) (hc : f.c = L.p k) :
    f.P g f.b g.b < f.P g f.a g.a := by
  obtain ⟨w⟩ := h.outer_cut y
  obtain ⟨a,ha,he,hx⟩ := h.lift_height (Ioo_subset_Icc_self y.imem)
  obtain ⟨b,hb,he',hx'⟩ := h.lift_height (Ioo_subset_Icc_self y.jmem)
  rw [y.low] at hx
  rw [y.high] at hx'
  have ha' := (w.middle_iff (Ioo_subset_Icc_self ha)).mp hx
  have hb' := (w.middle_iff (Ioo_subset_Icc_self hb)).mp hx'
  exact (h.finish_drop y w hc).trans
    ((jump w y.jmem y.high hc hb'.2 hb'.1.le le_rfl).trans
      ((h.horizontal_drop y w ha' hb' he he').trans
        ((jump w y.imem y.low hc ha'.1 le_rfl ha'.2.le).trans (h.start_drop y w hc))))

theorem outer :
    0 < L.σ * ((W f.c (g.z g.b) - W f.c (f.z f.b)) +
      (W f.c (f.z f.a) - W f.c (g.z g.a))) := by
  obtain ⟨k,hk,hc,hm⟩ := f.cut_level
  obtain ⟨y⟩ := f.cut hk.1 hm
  have hd := h.total_drop y hc
  simp only [P,chord,H_start,H_finish,exp_zero,mul_one,f.start,f.finish,g.start,g.finish,
    L.atA,sub_self,zero_mul,mul_zero] at hd
  linarith only [hd]

end Nested
end Arc

end Lienard
end PositiveCycles
