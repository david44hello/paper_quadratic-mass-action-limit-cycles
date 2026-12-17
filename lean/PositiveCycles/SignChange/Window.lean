/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SignChange.Realize

/-! # A first-return window that works in arbitrarily thin neighborhoods -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace SignChange

open Section

variable {f : Field} {p : Point} {C U : Orbit} {γ : ℝ → Point} {T : ℝ}

theorem make_window (h : PeriodicSolution f γ T)
    (hshort : ∀ t ∈ Ioo 0 T, γ t ≠ γ 0) (hn : (f.eval (γ 0)).2 < 0)
    {B : Orbit} (ho : IsOpen B) (hb : range γ ⊆ B) (hu : B ⊆ U)
    (hiso : ∀ D, PeriodicOrbit f D → D ⊆ B → D = range γ)
    (hi : ∀ᶠ g in 𝓝 f, ∀ D, PeriodicOrbit g D → D ⊆ B → Inside D p) :
    ∃ W : ReturnWindow f (range γ) p U, Controlled W := by
  obtain ⟨τ,ht⟩ := select_time h hn
  obtain ⟨R,hR,hgood⟩ := good_near ht h hshort hn ho hb
  obtain ⟨r,⟨hr,hr'⟩,hall⟩ := good_interval hR hgood
  have hzero (s) (hs : s ∈ Icc (-r) r) : delta (γ 0) τ f s = 0 ↔ s = 0 := by
    have hg := hall.self_of_nhds s hs
    refine ⟨Timing.fixed_unique f γ R hiso
      ⟨(neg_lt_neg hr').trans_le hs.1,hs.2.trans_lt hr'⟩ hg.down hg.hit,?_⟩
    rintro rfl
    exact (sub_zero _).trans (ht.fixed h)
  have hle := neg_le_self hr.le
  have hz := (hzero _ ⟨neg_nonpos.mpr hr.le,hr.le⟩).mpr rfl
  have he := mt (hzero _ (left_mem_Icc.mpr hle)).mp (neg_ne_zero.mpr hr.ne')
  have he' := mt (hzero _ (right_mem_Icc.mpr hle)).mp hr.ne'
  refine ⟨⟨γ 0,(1,0),R,r,delta (γ 0) τ,mem_range_self _,by simpa [cross] using hn,
    ⟨hr,hr'⟩,hz,⟨he,he'⟩,?_,?_,ht.variation h hn⟩,hzero,?_⟩
  · filter_upwards [hall] with g hg
    exact fun u h' => (hg u h').coefficients
  · filter_upwards [hall,hi] with g hg hgp
    refine ⟨fun u h' => (hg u h').analytic,fun u h' => (hg u h').hit.first,?_⟩
    intro heq s hs hzs
    obtain ⟨hc,hm⟩ := monotone_return hg
    exact Section.realize hs hr' hu heq hgp (fun u h' => (hg u h').hit)
      (fun u h' => (hg u h').down) hc hm hzs
  · intro V hV hcV
    filter_upwards [realize_near h hn hshort ht hr hr' hall hi hV hcV] with y hy hzy
    obtain ⟨A,ha,hsub,hp,hsec⟩ := hy hzy
    refine ⟨A,ha,hsub,hp,?_,old_turn ha.1 hp⟩
    intro t htm
    change SectionPoint (γ 0) (1,0) t ∈ A ↔ t = y.2
    rw [point_eq]
    exact hsec _ htm

theorem window (hc : C ∈ Nest f p) (hu : IsOpen U) (hs : C ⊆ U) :
    ∃ W : ReturnWindow f C p U, Controlled W := by
  obtain ⟨W,hw,hcw,hi⟩ := enclosure_stable hc.1.1 hc.2
  obtain ⟨_,V,hv,hcv,hiso⟩ := hc.1
  obtain ⟨γ,T,hγ,he,hn,hshort⟩ := choose_origin hc.1.1 hc.2.2
  let B := U ∩ V ∩ W
  have hb : C ⊆ B := subset_inter (subset_inter hs hcv) hcw
  rw [← he]
  refine make_window hγ hshort hn ((hu.inter hv).inter hw) (he.symm ▸ hb)
    (fun _ h => h.1.1) (fun D hd h => (hiso D hd (fun _ h' => (h h').1.2)).trans he.symm) ?_
  filter_upwards [hi] with g hg
  exact fun D hd h => hg D hd (fun _ h' => (h h').2)

end SignChange
end PositiveCycles
