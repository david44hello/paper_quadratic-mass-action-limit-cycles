/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.Return
import Mathlib.Tactic.Linarith

/-! # A closed segment in the trapping region -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

open Examples Turn

namespace Trap
variable (h : Trap)

theorem ray {y : ℝ} (hy : y ∈ Icc (1/24) h.upper) : (0,y) ∈ S h.d h.e :=
  (h.axis (hy.2.trans_lt h.interval.2)).mpr hy

theorem closed :
    ∃ y ∈ Icc (1/24) h.upper, ∃ t > (0:ℝ), ∃ γ,
      Segment song.field.eval (0,y) t γ ∧ γ t = (0,y) := by
  have hs := compact_S h.d h.e
  have hc : ContinuousOn omega (S h.d h.e) :=
    fun z hz => (h.smooth z hz).continuousAt.continuousWithinAt
  have hn := h.ray (left_mem_Icc.mpr h.interval.1.le)
  obtain ⟨T,-,hturn⟩ := long_enough (f := song.field.eval) hs ⟨_,hn⟩ hc h.speed
  obtain ⟨L⟩ := exists_family song.field.smooth h.smooth hs h.inward T
  let start := fun z : Point => (((0,z.1) : Point),z.2)
  have hd : Continuous start := by unfold start; fun_prop
  have hm : MapsTo start (Icc (1/24) h.upper ×ˢ Icc 0 T) (S h.d h.e ×ˢ Icc 0 T) :=
    fun _ hz => ⟨h.ray hz.1,hz.2⟩
  have hflow := L.cont.comp hd.continuousOn hm
  let θ := fun z : Point => Turn.angle omega (L.flow (0,z.1)) T z.2
  let r := fun z : Point => (L.flow (0,z.1) z.2).2
  have hθ : ContinuousOn θ (Icc (1/24) h.upper ×ˢ Icc 0 T) := hflow.snd
  have hr : ContinuousOn r (Icc (1/24) h.upper ×ˢ Icc 0 T) := hflow.fst.snd
  have hret (u : ℝ) (hu : u ∈ Icc (1/24) h.upper) (t : ℝ) (ht : t ∈ Icc 0 T)
      (he : θ (u,t) = 2*Real.pi) :=
    h.back L (hu.2.trans_lt h.interval.2) (h.ray hu) ht he
  have hmem (u : ℝ) (hu : u ∈ Icc (1/24) h.upper) (t : ℝ) (ht : t ∈ Icc 0 T)
      (he : θ (u,t) = 2*Real.pi) : r (u,t) ∈ Icc (1/24) h.upper := by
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
    ∃ D : Orbit, PeriodicOrbit song.field D ∧ D ⊆ S h.d h.e ∧
      ∃ y ∈ Icc (1/24) h.upper, (0,y) ∈ D := by
  obtain ⟨y,hy,T,hT,γ,hγ,he⟩ := h.closed
  have hn : song.field.eval (0,y) ≠ 0 := by
    rw [field]
    intro h₀
    have hp : P 0 y = 0 := congrArg Prod.fst h₀
    have hh := h.wpos _ (h.ray hy)
    simp [W,angle,hp] at hh
  obtain ⟨η,hη,h₀,hr⟩ := repeat_segment hT hγ he hn
  have hs := hγ.stays (compact_S h.d h.e) h.inward (h.ray hy)
  exact ⟨_,⟨η,T,hη,rfl⟩,hr.trans hs.image_subset,y,hy,0,h₀⟩

end Trap

end Charts.Far
end PositiveCycles
