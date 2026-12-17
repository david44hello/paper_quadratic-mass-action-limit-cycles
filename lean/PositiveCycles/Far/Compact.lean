/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.Axis
import Mathlib.Tactic.Linarith

/-! # Compactness of the periodic points on the section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

open Examples Turn LocalFlow

namespace Trap
variable (h : Trap) {D : Orbit} {u T : ℝ}

def hits := {y ∈ Icc (1/24) h.upper | ∃ D, PeriodicOrbit song.field D ∧ (0,y) ∈ D}

theorem trapped (hu : u ∈ Icc (1/24) h.upper) (hc : PeriodicOrbit song.field D)
    (hx : (0,u) ∈ D) : D ⊆ region := by
  intro z hz
  obtain ⟨γ,T,t,hγ,h₀,ht,he⟩ := Section.goes_through hc hz hx
  have hs : Segment song.field.eval (0,u) t γ := ⟨h₀, fun s _ => hγ.2.2.1 s⟩
  rw [← he]
  exact (hs.stays (compact_S h.d h.e) h.inward (h.ray hu) (right_mem_Icc.mpr ht)).1.1

theorem returns (L : Turn.Family song.field.eval omega (S h.d h.e) T)
    (hu : u ∈ h.hits) {t : ℝ} (ht : t ∈ Icc 0 T)
    (he : Turn.angle omega (L.flow (0,u)) T t = 2*Real.pi) :
    L.flow (0,u) t = (0,u) := by
  obtain ⟨hu,D,hD,hx⟩ := hu
  have h₁ := hu.2.trans_lt h.interval.2
  have hs := h.trapped hu hD hx
  obtain ⟨hp,hz⟩ := h.back L h₁ (h.ray hu) ht he
  have hg := L.segment _ (h.ray hu)
  have ha : Arc song.field (0,u) t (L.flow (0,u)) :=
    (Arc.positive ht.1).mpr ⟨hg.1,fun s hh => hg.2 _ (Icc_subset_Icc_right ht.2 hh)⟩
  have hm : (0,(L.flow (0,u) t).2) ∈ D := by
    have hh := Section.flow_mem hD hx t
    rw [ha.value] at hh
    exact (show L.flow (0,u) t = (0,(L.flow (0,u) t).2) from Prod.ext hz rfl) ▸ hh
  exact Prod.ext hz (le_antisymm (lowest hD hs hm hp u hx) (lowest hD hs hx h₁ _ hm))

theorem compact_hits : IsCompact h.hits := by
  have hc : ContinuousOn omega (S h.d h.e) :=
    fun z hz => (h.smooth z hz).continuousAt.continuousWithinAt
  have hn := h.ray (left_mem_Icc.mpr h.interval.1.le)
  obtain ⟨T,-,hturn⟩ := long_enough (f := song.field.eval) (compact_S h.d h.e) ⟨_,hn⟩ hc h.speed
  obtain ⟨L⟩ := exists_family song.field.smooth h.smooth (compact_S h.d h.e) h.inward T
  let box := Icc (1/24) h.upper ×ˢ Icc 0 T
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let start := fun z : Point => (((0,z.1) : Point),z.2)
  have hd : Continuous start := by unfold start; fun_prop
  have hm : MapsTo start box (S h.d h.e ×ˢ Icc 0 T) := fun _ hz => ⟨h.ray hz.1,hz.2⟩
  let phi := fun z : Point => lifted omega (L.flow (0,z.1)) T z.2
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
  have ha : Turn.angle omega (L.flow (0,y)) T t = 2*Real.pi := congrArg Prod.snd he
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with h₀|hp
    · change 0 = t at h₀
      rw [← h₀,angle_zero] at ha
      linarith [Real.pi_pos]
    · exact hp
  have hg := L.segment _ (h.ray hy)
  have hn' : song.field.eval (0,y) ≠ 0 := by
    rw [field]
    intro h₀
    have hp : P 0 y = 0 := congrArg Prod.fst h₀
    have hh := h.wpos _ (h.ray hy)
    simp [W,angle,hp] at hh
  obtain ⟨η,hη,h₀,_⟩ := repeat_segment ht'
    (show Segment song.field.eval (0,y) t (L.flow (0,y)) from
      ⟨hg.1,fun s hh => hg.2 _ (Icc_subset_Icc_right ht.2 hh)⟩) he' hn'
  exact ⟨hy,_,⟨η,t,hη,rfl⟩,0,h₀⟩

end Trap

end Charts.Far
end PositiveCycles
