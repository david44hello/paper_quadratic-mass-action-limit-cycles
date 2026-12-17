/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.SectionReturn
public import PositiveCycles.Examples.Repeat
import Mathlib.Tactic.Linarith

/-! # A closed solution segment on the annulus, with a specified ray crossing -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Frame

open Set Turn

variable {c : Frame} {G : Field}

theorem closed_arc (hc : c.smooth) (h : c.controls G) (hw : c.spins G) :
    ∃ u : ℝ, 0 < u ∧ c.ray u ∈ c.e '' K ∧ ∃ t > (0:ℝ), ∃ γ,
      Segment (reverseField G).eval (c.ray u) t γ ∧ γ t = c.ray u := by
  have hs := compact_K.image c.e.continuous
  have ho := omega_smooth hc G
  have hcω : ContinuousOn (c.ω G) (c.e '' K) :=
    fun z hz => (ho z hz).continuousAt.continuousWithinAt
  obtain ⟨T,-,hturn⟩ := long_enough (f := (reverseField G).eval) hs (nonempty_K.image c.e)
    hcω (fun _ => omega_pos hw)
  obtain ⟨L⟩ := exists_family (reverseField G).smooth ho hs (backward_inward h) T
  obtain ⟨a,b,hab,hi⟩ := ray_segment
  have hr (u : ℝ) (hu : u ∈ Icc a b) := c.ray_mem ((hi u).mp hu).2
  let start := fun z : ℝ × ℝ => (c.ray z.1,z.2)
  have hd : Continuous start := (c.continuous_ray.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo start (Icc a b ×ˢ Icc 0 T) ((c.e '' K) ×ˢ Icc 0 T) :=
    fun _ hz => ⟨hr _ hz.1,hz.2⟩
  have hflow := L.cont.comp hd.continuousOn hm
  let θ := fun z : ℝ × ℝ => angle (c.ω G) (L.flow (c.ray z.1)) T z.2
  let r := fun z : ℝ × ℝ => (c.coord (L.flow (c.ray z.1) z.2)).1
  have hθ : ContinuousOn θ (Icc a b ×ˢ Icc 0 T) := hflow.snd
  have hr' : ContinuousOn r (Icc a b ×ˢ Icc 0 T) :=
    c.continuous_coord.fst.comp_continuousOn hflow.fst
  have hret (u : ℝ) (hu : u ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 T) (he : θ (u,t) = 2*Real.pi) :=
    returns_to_ray hc L ((hi u).mp hu).1 (hr u hu) ht he
  have hmem (u : ℝ) (hu : u ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 T)
      (he : θ (u,t) = 2*Real.pi) : r (u,t) ∈ Icc a b := by
    obtain ⟨hp,hz⟩ := hret u hu t ht he
    have ha := preimage_mem (L.stays _ (hr u hu) ht)
    change AnnulusUV (c.coord (L.flow (c.ray u) t)).1 (c.coord (L.flow (c.ray u) t)).2 at ha
    rw [hz] at ha
    exact (hi _).mpr ⟨hp,ha⟩
  obtain ⟨u,hu,t,ht,he,hrx⟩ := fixed_on_graph hab hθ hr'
    (fun u hu => (hturn L _ (hr u hu)).1) (fun u hu => (hturn L _ (hr u hu)).2) hmem
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with hzero|hlt
    · subst t
      simp only [θ,angle_zero] at he
      linarith [Real.pi_pos]
    · exact hlt
  have hg := L.segment _ (hr u hu)
  refine ⟨u,((hi u).mp hu).1,hr u hu,t,ht',L.flow (c.ray u),
    ⟨hg.1,fun s hh => hg.2 s (Icc_subset_Icc_right ht.2 hh)⟩,?_⟩
  exact (at_ray (hret u hu t ht he).2).trans (congrArg c.ray hrx)

end Frame

end PositiveCycles.Examples
