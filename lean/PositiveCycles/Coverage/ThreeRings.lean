/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Stabilize

/-! # Three fresh annuli at the field with the angle fixed

Intersect the two pairwise neighborhoods for each reference image.
The annuli and return intervals are chosen before the next nearby
field. All three zeros in that field still change sign.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {f : Field} {C D E : Orbit}

theorem choose_band {X Y : Orbit} (hc : LimitCycle f C)
    (hx : IsOpen X) (hy : IsOpen Y) (hcx : C ⊆ X) (hcy : C ⊆ Y) :
    ∃ U, Narrow C U ∧ U ⊆ X ∧ U ⊆ Y ∧ IsOpen U ∧ C ⊆ U := by
  obtain ⟨p,hp⟩ := (unique_focus hc.1).1.exists
  obtain ⟨ε,hε,he,U,hU,hs⟩ := (eventually_mem_nhdsWithin.and
    (thin_ring hc.1 hp (hx.inter hy) (subset_inter hcx hcy))).exists
  exact ⟨U,⟨p,ε,hε,he,hU⟩,hs.trans inter_subset_left,hs.trans inter_subset_right,hU.1,hU.2.1⟩

theorem three_signed (h : Configuration f C D E)
    (hc : Continuing f C) (hd : Continuing f D) (he : Continuing f E) :
    ∃ U V W, Narrow C U ∧ Narrow D V ∧ Narrow E W ∧
      Disjoint U V ∧ Disjoint U W ∧ Disjoint V W ∧
      ∀ᶠ k in 𝓝 f, ∃ A B F, A ⊆ U ∧ B ⊆ V ∧ F ⊆ W ∧ Configuration k A B F ∧
        SignedAt k U A ∧ SignedAt k V B ∧ SignedAt k W F := by
  obtain ⟨hn,hm,hl⟩ := h.distinct
  have c := h.1
  have d := h.2.1
  have e := h.2.2.1
  obtain ⟨X,Y,hx,hy,cx,dy,hxy,h₁⟩ := preserves c d hn
  obtain ⟨X',Z,hx',hz,cx',ez,hxz,h₂⟩ := preserves c e hm
  obtain ⟨Y',Z',hy',hz',dy',ez',hyz,h₃⟩ := preserves d e hl
  obtain ⟨U,hU,u,u',hu,cu⟩ := choose_band c hx hx' cx cx'
  obtain ⟨V,hV,v,v',hv,dv⟩ := choose_band d hy hy' dy dy'
  obtain ⟨W,hW,w,w',hw,ew⟩ := choose_band e hz hz' ez ez'
  refine ⟨U,V,W,hU,hV,hW,hxy.mono u v,hxz.mono u' w,hyz.mono v' w',?_⟩
  filter_upwards [h₁,h₂,h₃,hc.near hu cu,hd.near hv dv,he.near hw ew]
    with k hcd hce hde ha hb hf
  obtain ⟨A,hA,au,sa⟩ := ha
  obtain ⟨B,hB,bv,sb⟩ := hb
  obtain ⟨F,hF,fw,sf⟩ := hf
  refine ⟨A,B,F,au,bv,fw,h.transfer hA hB hF ?_ ?_ ?_,sa,sb,sf⟩
  · exact hcd A B hA.1 hB.1 (au.trans u) (bv.trans v)
  · exact hce A F hA.1 hF.1 (au.trans u') (fw.trans w)
  · exact hde B F hB.1 hF.1 (bv.trans v') (fw.trans w')

theorem three_bands (h : Configuration f C D E)
    (hc : Continuing f C) (hd : Continuing f D) (he : Continuing f E) :
    ∃ U V W, Narrow C U ∧ Narrow D V ∧ Narrow E W ∧
      Disjoint U V ∧ Disjoint U W ∧ Disjoint V W ∧
      ∀ᶠ k in 𝓝 f, ∃ A B F, A ⊆ U ∧ B ⊆ V ∧ F ⊆ W ∧ Configuration k A B F := by
  obtain ⟨U,V,W,hU,hV,hW,h₁,h₂,h₃,hh⟩ := three_signed h hc hd he
  refine ⟨U,V,W,hU,hV,hW,h₁,h₂,h₃,?_⟩
  filter_upwards [hh] with k hk
  obtain ⟨A,B,F,ha,hb,hf,hc',_⟩ := hk
  exact ⟨A,B,F,ha,hb,hf,hc'⟩

end Coverage
end PositiveCycles
