/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Graph
import Mathlib.Topology.Order.IntermediateValue

/-! # Strict nesting for disjoint arcs and interior contact for interlaced ends -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

variable {L : Side} {f g : Arc L}

def Apart (f g : Arc L) : Prop :=
  ∀ t ∈ times f, ∀ s ∈ times g, f.z t = g.z s → f.x t ≠ g.x s

theorem meet_width {a b : ℝ} (h : a ≤ b) (hf : Icc a b ⊆ levels f) (hg : Icc a b ⊆ levels g)
    (ha : width f a ≤ width g a) (hb : width g b ≤ width f b) :
    ∃ y ∈ Icc a b, width f y = width g y := by
  have hc := ((width_cont f).mono hf).sub ((width_cont g).mono hg)
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc h hc
    (show (0:ℝ) ∈ Icc (width f a - width g a) (width f b - width g b) from
      ⟨sub_nonpos.mpr ha,sub_nonneg.mpr hb⟩)
  exact ⟨y,hy,sub_eq_zero.mp hz⟩

theorem interlace (hl : lo g < lo f) (hh : hi g < hi f) :
    ∃ t ∈ Ioo f.a f.b, ∃ s ∈ Ioo g.a g.b, f.z t = g.z s ∧ f.x t = g.x s := by
  have h := (lo_neg f).trans (hi_pos g)
  have ha : width f (lo f) < width g (lo f) :=
    (width_low f).trans_lt (width_pos g ⟨hl,h⟩)
  have hb : width g (hi g) < width f (hi g) :=
    (width_high g).trans_lt (width_pos f ⟨h,hh⟩)
  obtain ⟨y,hy,he⟩ := meet_width h.le (Icc_subset_Icc le_rfl hh.le)
    (Icc_subset_Icc hl.le le_rfl) ha.le hb.le
  have hm : lo f < y := hy.1.lt_of_ne (by rintro rfl; exact ha.ne he)
  have hn : y < hi g := hy.2.lt_of_ne (by rintro rfl; exact hb.ne he.symm)
  have hf : y ∈ Ioo (lo f) (hi f) := ⟨hm,hn.trans hh⟩
  have hg : y ∈ Ioo (lo g) (hi g) := ⟨hl.trans hm,hn⟩
  exact ⟨_,atLevel_inside f hf,_,atLevel_inside g hg,
    (atLevel_spec f (Ioo_subset_Icc_self hf)).2.trans
      (atLevel_spec g (Ioo_subset_Icc_self hg)).2.symm,he⟩

theorem nested (ha : Apart f g) (hl : lo g < lo f) : f.Nested g := by
  have hh : hi f < hi g := by
    rcases lt_trichotomy (hi f) (hi g) with h|h|h
    · exact h
    · exact (ha _ (right_mem_Icc.mpr f.length.le) _ (right_mem_Icc.mpr g.length.le) h
        (f.finish.trans g.finish.symm)).elim
    obtain ⟨t,ht,s,hs,hz,hx⟩ := interlace hl h
    exact (ha _ (Ioo_subset_Icc_self ht) _ (Ioo_subset_Icc_self hs) hz hx).elim
  refine ⟨hl,hh,?_⟩
  intro t ht s hs hz
  have hlow : width f (lo f) < width g (lo f) :=
    (width_low f).trans_lt (width_pos g ⟨hl,(span f).trans hh⟩)
  have ht' : f.z t ∈ levels f := (levels_eq f).symm ▸ mem_image_of_mem _ ht
  rw [← read_width f ht,← read_width g hs,← hz]
  by_contra! hn
  have hf : Icc (lo f) (f.z t) ⊆ levels f := Icc_subset_Icc le_rfl ht'.2
  have hg : Icc (lo f) (f.z t) ⊆ levels g := Icc_subset_Icc hl.le (ht'.2.trans hh.le)
  obtain ⟨y,hy,he⟩ := meet_width ht'.1 hf hg hlow.le hn
  obtain ⟨ht₁,hz₁⟩ := atLevel_spec f (hf hy)
  obtain ⟨ht₂,hz₂⟩ := atLevel_spec g (hg hy)
  exact ha _ ht₁ _ ht₂ (hz₁.trans hz₂.symm) he

end Lienard.Pairing
end PositiveCycles
