/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Trap
import Mathlib.Tactic.Linarith

/-! # A periodic image from the one-turn graph -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

open Turn

namespace Trap
variable {f : Field} (h : Trap f)

theorem ne_zero {z : Point} (hz : z ∈ h.K) : f.eval z ≠ 0 := by
  intro he
  have hp := h.wpos _ hz
  simp [spin,he] at hp

theorem closed :
    ∃ y ∈ Icc (h.L) h.U, ∃ t > (0:ℝ), ∃ γ,
      Segment f.eval (0,y) t γ ∧ γ t = (0,y) := by
  have hs := h.compact
  have hc : ContinuousOn h.omega (h.K) :=
    fun z hz => (h.smooth z hz).continuousAt.continuousWithinAt
  have hn := h.ray (left_mem_Icc.mpr h.interval.1.le)
  obtain ⟨T,-,hturn⟩ := long_enough (f := f.eval) hs ⟨_,hn⟩ hc h.speed
  obtain ⟨L⟩ := exists_family f.smooth h.smooth hs h.inward T
  let start := fun z : Point => (((0,z.1) : Point),z.2)
  have hd : Continuous start := by unfold start; fun_prop
  have hm : MapsTo start (Icc (h.L) h.U ×ˢ Icc 0 T) (h.K ×ˢ Icc 0 T) :=
    fun _ hz => ⟨h.ray hz.1,hz.2⟩
  have hflow := L.cont.comp hd.continuousOn hm
  let θ := fun z : Point => Turn.angle h.omega (L.flow (0,z.1)) T z.2
  let r := fun z : Point => (L.flow (0,z.1) z.2).2
  have hθ : ContinuousOn θ (Icc (h.L) h.U ×ˢ Icc 0 T) := hflow.snd
  have hr : ContinuousOn r (Icc (h.L) h.U ×ˢ Icc 0 T) := hflow.fst.snd
  have hret (u : ℝ) (hu : u ∈ Icc (h.L) h.U) (t : ℝ) (ht : t ∈ Icc 0 T)
      (he : θ (u,t) = 2*Real.pi) :=
    h.back L (hu.2.trans_lt h.interval.2) (h.ray hu) ht he
  have hmem (u : ℝ) (hu : u ∈ Icc (h.L) h.U) (t : ℝ) (ht : t ∈ Icc 0 T)
      (he : θ (u,t) = 2*Real.pi) : r (u,t) ∈ Icc (h.L) h.U := by
    obtain ⟨hp,hz⟩ := hret u hu t ht he
    apply (h.axis hp).mp
    have hh : L.flow (0,u) t = (0,(L.flow (0,u) t).2) := Prod.ext hz rfl
    exact hh ▸ L.stays _ (h.ray hu) ht
  obtain ⟨u,hu,t,ht,he,hrx⟩ := fixed_on_graph h.interval.1.le hθ hr
    (fun u hu => (hturn L _ (h.ray hu)).1) (fun u hu => (hturn L _ (h.ray hu)).2) hmem
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with hzero|hlt
    · subst t
      simp only [θ,angle_zero] at he
      linarith [Real.pi_pos]
    · exact hlt
  have hg := L.segment _ (h.ray hu)
  exact ⟨u,hu,t,ht',L.flow (0,u),⟨hg.1,fun s hh => hg.2 s (Icc_subset_Icc_right ht.2 hh)⟩,
    Prod.ext (hret u hu t ht he).2 hrx⟩

theorem periodic :
    ∃ D : Orbit, PeriodicOrbit f D ∧ D ⊆ h.K ∧
      ∃ y ∈ Icc (h.L) h.U, (0,y) ∈ D := by
  obtain ⟨y,hy,T,hT,γ,hγ,he⟩ := h.closed
  have hn : f.eval (0,y) ≠ 0 := h.ne_zero (h.ray hy)
  obtain ⟨η,hη,h₀,hr⟩ := repeat_segment hT hγ he hn
  have hs := hγ.stays h.compact h.inward (h.ray hy)
  exact ⟨_,⟨η,T,hη,rfl⟩,hr.trans hs.image_subset,y,hy,0,h₀⟩

end Trap

end Charts.Chen
end PositiveCycles
