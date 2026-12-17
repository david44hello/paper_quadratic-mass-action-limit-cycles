/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.RadialBand

/-! # Pairwise neighborhoods preserving nesting and separation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {f k : Field} {C D A B : Orbit} {p q : Point}

theorem SameArrangement.swap (h : SameArrangement C D A B) : SameArrangement D C B A :=
  ⟨h.2.1,h.1,disjoint_comm.trans (h.2.2.trans disjoint_comm)⟩

theorem same_nested (hc : PeriodicOrbit f C) (hd : PeriodicOrbit f D)
    (ha : PeriodicOrbit k A) (hb : PeriodicOrbit k B) (h : Within C D) (h' : Within A B) :
    SameArrangement C D A B :=
  ⟨iff_of_true h h', iff_of_false (within_order hc hd h) (within_order ha hb h'),
    iff_of_false (within_intersects hc h) (within_intersects ha h')⟩

theorem same_apart (hc : PeriodicOrbit f C) (hd : PeriodicOrbit f D)
    (ha : PeriodicOrbit k A) (hb : PeriodicOrbit k B)
    (h : Disjoint (InteriorOf C) (InteriorOf D))
    (h' : Disjoint (InteriorOf A) (InteriorOf B)) :
    SameArrangement C D A B :=
  ⟨iff_of_false (fun u => within_intersects hc u h) (fun u => within_intersects ha u h'),
    iff_of_false (fun u => within_intersects hd u h.symm) (fun u => within_intersects hb u h'.symm),
    iff_of_true h h'⟩

def Preserves (f : Field) (C D : Orbit) : Prop :=
  ∃ U V : Orbit, IsOpen U ∧ IsOpen V ∧ C ⊆ U ∧ D ⊆ V ∧ Disjoint U V ∧
    ∀ᶠ k in 𝓝 f, ∀ A B, PeriodicOrbit k A → PeriodicOrbit k B → A ⊆ U → B ⊆ V →
      SameArrangement C D A B

theorem Preserves.swap (h : Preserves f C D) : Preserves f D C := by
  obtain ⟨U,V,hu,hv,hc,hd,hdis,he⟩ := h
  refine ⟨V,U,hv,hu,hd,hc,hdis.symm,?_⟩
  filter_upwards [he] with g hg
  exact fun A B ha hb ha' hb' => (hg B A hb ha hb' ha').swap

theorem preserve_nested (hc : C ∈ Nest f p) (hd : D ∈ Nest f p)
    (h : Within C D) : Preserves f C D := by
  obtain ⟨U,V,hu,hv,hc',hd',hdis,he⟩ := nest_neighborhood hc hd h
  refine ⟨U,V,hu,hv,hc',hd',hdis,?_⟩
  filter_upwards [he] with g hg
  exact fun A B ha hb ha' hb' =>
    same_nested hc.1.1 hd.1.1 ha hb h (hg A B ha hb ha' hb')

theorem preserve_apart (hc : C ∈ Nest f p) (hd : D ∈ Nest f q)
    (h : p ≠ q) : Preserves f C D := by
  obtain ⟨I⟩ := isocline_pair (f := f) h ⟨C,hc⟩ ⟨D,hd⟩
  let U := {z | 0 < I.divider.eval z}
  let V := {z | 0 < I.divider.negate.eval z}
  have hs : Disjoint U V := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    change 0 < I.divider.negate.eval z at hz'
    rw [Line.negate_eval, neg_pos] at hz'
    exact hz'.not_gt hz
  refine ⟨U,V,isOpen_lt continuous_const I.divider.continuous_eval,
    isOpen_lt continuous_const I.divider.negate.continuous_eval,
    fun _ hz => I.positive_direct hc _ hz, fun _ hz => I.reverse.positive_direct hd _ hz, hs, ?_⟩
  exact Eventually.of_forall fun _ A B ha hb ha' hb' =>
    same_apart hc.1.1 hd.1.1 ha hb ((separate_iff hc hd).mpr h)
      (line_separation I.divider_proper (fun _ hz => ha' hz) (fun _ hz => hb' hz))

theorem preserves (hc : LimitCycle f C) (hd : LimitCycle f D) (hne : C ≠ D) :
    Preserves f C D := by
  obtain ⟨p,hp⟩ := (unique_focus hc.1).1.exists
  obtain ⟨q,hq⟩ := (unique_focus hd.1).1.exists
  have hcp : C ∈ Nest f p := ⟨hc,hp⟩
  have hdq : D ∈ Nest f q := ⟨hd,hq⟩
  by_cases he : p = q
  · subst q
    rcases nested hcp hdq hne with h|h
    · exact preserve_nested hcp hdq h
    · exact (preserve_nested hdq hcp h).swap
  exact preserve_apart hcp hdq he

theorem stable_pair (hc : LimitCycle f C) (hd : LimitCycle f D) (hne : C ≠ D)
    {X Y : Orbit} (hx : IsOpen X) (hy : IsOpen Y) (hcX : C ⊆ X) (hdY : D ⊆ Y) :
    ∃ U V : Orbit, IsOpen U ∧ IsOpen V ∧ C ⊆ U ∧ D ⊆ V ∧ U ⊆ X ∧ V ⊆ Y ∧ Disjoint U V ∧
      ∀ᶠ k in 𝓝 f, ∀ A B, PeriodicOrbit k A → PeriodicOrbit k B → A ⊆ U → B ⊆ V →
        SameArrangement C D A B := by
  obtain ⟨U,V,hu,hv,hc',hd',hs,he⟩ := preserves hc hd hne
  refine ⟨U ∩ X,V ∩ Y,hu.inter hx,hv.inter hy,subset_inter hc' hcX,subset_inter hd' hdY,
    inter_subset_right,inter_subset_right,hs.mono inter_subset_left inter_subset_left,?_⟩
  filter_upwards [he] with g hg
  exact fun A B ha hb ha' hb' => hg A B ha hb
    (ha'.trans inter_subset_left) (hb'.trans inter_subset_left)

end Coverage
end PositiveCycles
