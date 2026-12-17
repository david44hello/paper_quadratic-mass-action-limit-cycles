/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.GoodSection

/-! # The analytic first-return theorem for quadratic fields

The section is horizontal at a point of negative vertical velocity. A
single neighborhood controls the whole small section and the full time
interval of the first return. No simplicity hypothesis is imposed on the
original displacement zero.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

theorem build_window (h : PeriodicSolution f γ T)
    (hshort : ∀ t ∈ Ioo 0 T, γ t ≠ γ 0) (hn : (f.eval (γ 0)).2 < 0)
    {U V : Set Point} (ho : IsOpen V) (hv : range γ ⊆ V) (hu : V ⊆ U)
    (hiso : ∀ D, PeriodicOrbit f D → D ⊆ V → D = range γ)
    (hinside : ∀ᶠ g in 𝓝 f, ∀ D, PeriodicOrbit g D → D ⊆ V → Inside D p) :
    Nonempty (ReturnWindow f (range γ) p U) := by
  obtain ⟨τ,ht⟩ := select_time h hn
  obtain ⟨R,hR,hgood⟩ := good_near ht h hshort hn ho hv
  obtain ⟨r,⟨hr,hr'⟩,all⟩ := good_interval hR hgood
  have hbound (s : ℝ) (hs : s ∈ Icc (-r) r) (hne : s ≠ 0) :
      delta (γ 0) τ f s ≠ 0 := by
    have hg := all.self_of_nhds s hs
    exact fun hz => hne (Timing.fixed_unique f γ R hiso
      ⟨(neg_lt_neg hr').trans_le hs.1,hs.2.trans_lt hr'⟩ hg.down hg.hit hz)
  have hle := neg_le_self hr.le
  refine ⟨⟨γ 0,(1,0),R,r,delta (γ 0) τ,mem_range_self _,?_,⟨hr,hr'⟩,?_,
    ⟨hbound _ (left_mem_Icc.mpr hle) (neg_ne_zero.mpr hr.ne'),
     hbound _ (right_mem_Icc.mpr hle) hr.ne'⟩,?_,?_,ht.variation h hn⟩⟩
  · simpa [cross] using hn
  · exact (sub_zero _).trans (ht.fixed h)
  · filter_upwards [all] with g hg
    exact fun u hu => (hg u hu).coefficients
  · filter_upwards [all,hinside] with g hg hgp
    refine ⟨fun u h' => (hg u h').analytic,fun u h' => (hg u h').hit.first,?_⟩
    intro he s hs hz
    obtain ⟨hc,hm⟩ := monotone_return hg
    exact realize hs hr' hu he hgp (fun u h' => (hg u h').hit)
      (fun u h' => (hg u h').down) hc hm hz

end Section

/-- The return-map input is a theorem, including its signed variation. -/
theorem return_theory : ReturnTheory := by
  intro f C p U hC hu hc
  have ho := hC.1.1
  obtain ⟨W,hw,hcw,hinside⟩ := enclosure_stable ho hC.2
  obtain ⟨_,V,hv,hcv,hiso⟩ := hC.1
  obtain ⟨γ,T,hγ,hr,hn,hshort⟩ := Section.choose_origin ho hC.2.2
  let B := U ∩ V ∩ W
  have hb : IsOpen B := (hu.inter hv).inter hw
  have hcb : C ⊆ B := subset_inter (subset_inter hc hcv) hcw
  rw [← hr]
  refine Section.build_window hγ hshort hn hb (hr.symm ▸ hcb)
    (fun _ h => h.1.1) (fun D hd hs => (hiso D hd (fun _ h => (hs h).1.2)).trans hr.symm) ?_
  filter_upwards [hinside] with g hg
  exact fun D hd hs => hg D hd (fun _ h => (hs h).2)

end PositiveCycles
