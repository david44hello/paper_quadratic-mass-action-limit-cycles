/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Axis
import Mathlib.Tactic.Linarith

/-! # The lowest periodic point belongs to an isolated cycle -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

open Turn LocalFlow

namespace Trap
variable {f : Field} (h : Trap f) {D : Orbit} {u T : ℝ}

def hits := {y ∈ Icc h.L h.U | ∃ D, PeriodicOrbit f D ∧ (0,y) ∈ D}

theorem trapped (hu : u ∈ Icc h.L h.U) (hc : PeriodicOrbit f D)
    (hx : (0,u) ∈ D) : D ⊆ h.K := by
  intro z hz
  obtain ⟨γ,T,t,hγ,h₀,ht,he⟩ := Section.goes_through hc hz hx
  have hs : Segment f.eval (0,u) t γ := ⟨h₀, fun s _ => hγ.2.2.1 s⟩
  rw [← he]
  exact (hs.stays h.compact h.inward (h.ray hu) (right_mem_Icc.mpr ht))

theorem returns (L : Turn.Family f.eval h.omega h.K T)
    (hu : u ∈ h.hits) {t : ℝ} (ht : t ∈ Icc 0 T)
    (he : Turn.angle h.omega (L.flow (0,u)) T t = 2*Real.pi) :
    L.flow (0,u) t = (0,u) := by
  obtain ⟨hu,D,hD,hx⟩ := hu
  have h₁ := hu.2.trans_lt h.interval.2
  have hs := h.trapped hu hD hx
  obtain ⟨hp,hz⟩ := h.back L h₁ (h.ray hu) ht he
  have hg := L.segment _ (h.ray hu)
  have ha : Arc f (0,u) t (L.flow (0,u)) :=
    (Arc.positive ht.1).mpr ⟨hg.1,fun s hh => hg.2 _ (Icc_subset_Icc_right ht.2 hh)⟩
  have hm : (0,(L.flow (0,u) t).2) ∈ D := by
    have hh := Section.flow_mem hD hx t
    rw [ha.value] at hh
    exact (show L.flow (0,u) t = (0,(L.flow (0,u) t).2) from Prod.ext hz rfl) ▸ hh
  exact Prod.ext hz (le_antisymm (h.lowest hD hs hm hp u hx) (h.lowest hD hs hx h₁ _ hm))

theorem compact_hits : IsCompact h.hits := by
  have hc : ContinuousOn h.omega h.K :=
    fun z hz => (h.smooth z hz).continuousAt.continuousWithinAt
  have hn := h.ray (left_mem_Icc.mpr h.interval.1.le)
  obtain ⟨T,-,hturn⟩ := long_enough (f := f.eval) h.compact ⟨_,hn⟩ hc h.speed
  obtain ⟨L⟩ := exists_family f.smooth h.smooth h.compact h.inward T
  let box := Icc h.L h.U ×ˢ Icc 0 T
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let start := fun z : Point => (((0,z.1) : Point),z.2)
  have hd : Continuous start := by unfold start; fun_prop
  have hm : MapsTo start box (h.K ×ˢ Icc 0 T) := fun _ hz => ⟨h.ray hz.1,hz.2⟩
  let phi := fun z : Point => lifted h.omega (L.flow (0,z.1)) T z.2
  let target := fun z : Point => (((0,z.1) : Point),2*Real.pi)
  have hphi : ContinuousOn phi box := L.cont.comp hd.continuousOn hm
  have htarget : Continuous target := by unfold target; fun_prop
  have hgraph : IsCompact {z ∈ box | phi z = target z} :=
    hk.of_isClosed_subset (hk.isClosed.isClosed_eq hphi htarget.continuousOn)
      (fun _ hz => hz.1)
  suffices h.hits = Prod.fst '' {z ∈ box | phi z = target z} by
    rw [this]
    exact hgraph.image continuous_fst
  ext u
  constructor
  · intro hu
    obtain ⟨t,ht,he⟩ := (hturn L _ (h.ray hu.1)).1
    exact ⟨(u,t),⟨⟨hu.1,ht⟩,Prod.ext (h.returns L hu ht he) he⟩,rfl⟩
  rintro ⟨⟨y,t⟩,⟨⟨hy,ht⟩,he⟩,rfl⟩
  have he' : L.flow (0,y) t = (0,y) := congrArg Prod.fst he
  have ha : Turn.angle h.omega (L.flow (0,y)) T t = 2*Real.pi := congrArg Prod.snd he
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with h₀|hp
    · change 0 = t at h₀
      rw [← h₀,angle_zero] at ha
      linarith [Real.pi_pos]
    · exact hp
  have hg := L.segment _ (h.ray hy)
  have hn' : f.eval (0,y) ≠ 0 := h.ne_zero (h.ray hy)
  obtain ⟨η,hη,h₀,_⟩ := repeat_segment ht'
    (show Segment f.eval (0,y) t (L.flow (0,y)) from
      ⟨hg.1,fun s hh => hg.2 _ (Icc_subset_Icc_right ht.2 hh)⟩) he' hn'
  exact ⟨hy,_,⟨η,t,hη,rfl⟩,0,h₀⟩

theorem above (hy : u ∈ h.hits) : h.L < u := by
  obtain ⟨hi,D,hD,hh⟩ := hy
  have hs := h.trapped hi hD hh
  obtain ⟨γ,h₀,hr,hd⟩ := hD.rebase hh
  refine hi.1.lt_of_ne fun he => h.edge γ (by rw [he,h₀]) (hd 0) ?_
  exact fun t => hs (by rw [← hr]; exact mem_range_self _)

/-- A limit cycle meeting the given interval and no other point on the downward ray. -/
theorem isolated :
    ∃ D : Orbit, LimitCycle f D ∧ ∃ y ∈ Ioc h.L h.U, (0,y) ∈ D ∧
      ∀ v : ℝ, v < 0 → (0,v) ∈ D → v = y := by
  obtain ⟨D,hD,_,y,hy,hh⟩ := h.periodic
  obtain ⟨m,hm,hmin⟩ := h.compact_hits.exists_isLeast ⟨y,hy,D,hD,hh⟩
  have hlow := h.above hm
  obtain ⟨hi,A,hA,hx⟩ := hm
  refine ⟨A,?_,m,⟨hlow,hi.2⟩,hx,?_⟩
  · by_contra hn
    have hc : Continuous (fun t : ℝ => ((0,t) : Point)) := by fun_prop
    have hp := (hc.tendsto m).eventually (Far.open_orbit hA hn hx)
    obtain ⟨t,⟨ht,ht'⟩,hlt⟩ := (((hp.and (eventually_gt_nhds hlow)).filter_mono
      (nhdsWithin_le_nhds (s := Iio m))).and self_mem_nhdsWithin).exists
    change t < m at hlt
    exact hlt.not_ge (hmin ⟨⟨ht'.le,hlt.le.trans hi.2⟩,ht⟩)
  · intro v hv he
    have hs := h.trapped hi hA hx
    exact le_antisymm (h.lowest hA hs he hv _ hx)
      (h.lowest hA hs hx (hi.2.trans_lt h.interval.2) _ he)

end Trap

end Charts.Chen
end PositiveCycles
