/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Loop
public import PositiveCycles.Pairing.Splice
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # An ascending leg after a bottom hit and before a top hit -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

theorem next_zero {x : ℝ → ℝ} {a c T : ℝ} (hc : Continuous x) (hp : Function.Periodic x T)
    (hT : 0 < T) (ha : x a = 0) (hac : a < c) (hx : ∀ u ∈ Ioo a c, 0 < x u) :
    ∃ b > a, x b = 0 ∧ ∀ u ∈ Ioo a b, 0 < x u := by
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hac (lt_add_of_pos_right a hT))
  obtain ⟨hvc,hvT⟩ := lt_min_iff.mp hv'
  have hk : IsCompact (Icc v (a+T) ∩ {u | x u = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨b,⟨hb,hb'⟩,hle⟩ := hk.exists_isLeast
    ⟨a+T,right_mem_Icc.mpr hvT.le,(hp a).trans ha⟩
  refine ⟨b,hv.trans_le hb.1,hb',?_⟩
  intro u hu
  rcases lt_or_ge u v with h|h
  · exact hx _ ⟨hu.1,h.trans hvc⟩
  by_contra! hn
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' h hc.continuousOn
    (show (0:ℝ) ∈ Icc (x u) (x v) from ⟨hn,(hx v ⟨hv,hvc⟩).le⟩)
  exact (hw.2.trans_lt hu.2).not_ge
    (hle ⟨⟨hw.1,hw.2.trans (hu.2.le.trans hb.2)⟩,hw'⟩)

namespace Loop

variable {L : Side} (f : Loop L) {a b : ℝ}

def image := range (fun t => (f.x t,f.z t))

theorem leg (hab : a < b) (ha : f.x a = 0) (hb : f.x b = 0)
    (hp : ∀ t ∈ Ioo a b, 0 < f.x t) :
    ∃ g : Arc L, Traced g f.image ∧ lo g = f.z a ∧ hi g = f.z b := by
  have hbot : f.z a < 0 := by
    apply (f.regular a ha).lt_or_gt.resolve_right
    intro hz
    obtain ⟨u,hu,hu'⟩ := ((f.down ha hz).2.and
      ((eventually_lt_nhds hab).filter_mono nhdsWithin_le_nhds)).and
      eventually_mem_nhdsWithin |>.exists
    exact (hp u ⟨hu',hu.2⟩).not_gt (neg_pos.mp hu.1)
  have htop : 0 < f.z b := by
    apply (f.regular b hb).lt_or_gt.resolve_left
    intro hz
    obtain ⟨u,hu,hu'⟩ := ((f.up hb hz).1.and
      ((eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds)).and
      eventually_mem_nhdsWithin |>.exists
    exact (hp u ⟨hu.2,hu'⟩).not_gt hu.1
  let g : Arc L := ⟨f.x,f.z,f.r,a,b,hab,ha,hb,hbot,htop,
    fun t ht => ⟨hp t ht,f.bound t⟩,f.speed,f.cont,f.dx,f.dz⟩
  exact ⟨g,fun t _ => ⟨t,rfl⟩,rfl,rfl⟩

theorem from_low (h : ∀ t, f.z a ≤ f.z t) :
    ∃ g : Arc L, Traced g f.image ∧ lo g = f.z a := by
  obtain ⟨hx,hz⟩ := f.lowest h
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (f.up hx hz).2
  obtain ⟨b,hab,hb,hpos⟩ := next_zero f.cx f.periodicX f.period hx hc (fun _ hu => hc' hu)
  obtain ⟨g,hg,he,_⟩ := f.leg hab hx hb hpos
  exact ⟨g,hg,he⟩

theorem to_high (h : ∀ t, f.z t ≤ f.z b) :
    ∃ g : Arc L, Traced g f.image ∧ hi g = f.z b := by
  obtain ⟨hx,hz⟩ := f.highest h
  obtain ⟨c,hc,hc'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (f.down hx hz).1
  have hc₁ : 0-b < 0-c := sub_lt_sub_left hc 0
  obtain ⟨v,hv,he,hp⟩ := next_zero (x := fun t => f.x (0-t))
    (f.cx.comp (continuous_const.sub continuous_id)) (f.periodicX.const_sub 0) f.period
    (by simpa using hx : f.x (0-(0-b)) = 0) hc₁
    (fun t ht => neg_neg_iff_pos.mp (hc' (show 0-t ∈ Ioo c b from
      ⟨by linarith [ht.2],by linarith [ht.1]⟩)))
  have hpos (u : ℝ) (hu : u ∈ Ioo (0-v) b) : 0 < f.x u := by
    simpa using hp (0-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  obtain ⟨g,hg,_,hh⟩ := f.leg (a := 0-v) (b := b) (by linarith) he hx hpos
  exact ⟨g,hg,hh⟩

end Loop

end Lienard.Pairing
end PositiveCycles
