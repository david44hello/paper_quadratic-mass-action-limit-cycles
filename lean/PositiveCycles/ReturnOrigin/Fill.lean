/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReturnOrigin.Axis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # The compact region between two periodic images -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.ReturnOrigin

open Examples Turn Metric
variable {D C : Orbit} {p : Point} {γ : ℝ → Point} {T : ℝ}

def fill (D : Orbit) := {z | z ∈ D ∨ Inside D z}
def band (C D : Orbit) := fill C ∩ {z | Inside D z}ᶜ

theorem open_inside (h : IsClosed D) : IsOpen {z | Inside D z} := by
  apply Metric.isOpen_iff.mpr
  intro z hz
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h.isOpen_compl z (show Inside D z from hz).1
  exact ⟨r,hr,fun _ hp => Collar.propagate (convex_ball z r).isPreconnected hb
    (mem_ball_self hr) hp hz⟩

theorem closed_fill (h : IsClosed D) : IsClosed (fill D) := by
  rw [← isOpen_compl_iff]
  apply Metric.isOpen_iff.mpr
  intro z hz
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h.isOpen_compl z (fun he => hz (Or.inl he))
  refine ⟨r,hr,fun p hp hh => ?_⟩
  rcases hh with hm|hi
  · exact hb hp hm
  exact hz (Or.inr (Collar.propagate (convex_ball z r).isPreconnected hb hp (mem_ball_self hr) hi))

theorem radial (hi : Inside D p) (hn : p ≠ 0) :
    ∃ u > (1:ℝ), u • p ∈ D := by
  obtain ⟨t,ht,hh⟩ := hi.hit p hn
  have hp := ht.lt_of_ne (fun he => hi.1 (by simpa only [← he,zero_smul,add_zero] using hh))
  exact ⟨1+t,lt_add_of_pos_right _ hp,by rwa [add_smul,one_smul]⟩

theorem compact_fill (hc : IsCompact C) (hi : Inside C 0) : IsCompact (fill C) := by
  obtain ⟨R,hr⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨t,_,ht⟩ := hi.hit (1,0) (by simp)
  have hp : 0 ≤ R := (norm_nonneg _).trans (hr _ ht)
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Point) R) (closed_fill hc.isClosed)
  intro z hz
  rw [mem_closedBall_zero_iff]
  rcases hz with h|h
  · exact hr z h
  by_cases hn : z = 0
  · rwa [hn,norm_zero]
  obtain ⟨u,hu,hh⟩ := radial h hn
  have hw : ‖u • z‖ ≤ R := hr _ hh
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hu)] at hw
  exact (le_mul_of_one_le_left (norm_nonneg _) hu.le).trans hw

theorem compact_band (hc : C ∈ Nest song.field 0) (hd : PeriodicOrbit song.field D) :
    IsCompact (band C D) :=
  (compact_fill hc.1.1.compact hc.2.2).inter_right (open_inside hd.compact.isClosed).isClosed_compl

theorem along (hc : PeriodicOrbit song.field C)
    (hg : Segment song.field.eval p T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ t ∈ C ↔ p ∈ C := by
  have he := ((LocalFlow.Arc.positive ht.1).mpr
    (show Segment song.field.eval p t γ from
      ⟨hg.1,fun _ hs => hg.2 _ (Icc_subset_Icc_right ht.2 hs)⟩)).value
  rw [← he]
  exact ⟨fun h => Far.flow_back hc h,fun h => Section.flow_mem hc h _⟩

theorem stays_inside (hc : PeriodicOrbit song.field C)
    (hg : Segment song.field.eval p T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Inside C (γ t) ↔ Inside C p := by
  by_cases h : p ∈ C
  · exact iff_of_false (fun hh => hh.1 ((along hc hg ht).mpr h)) (fun hh => hh.1 h)
  have hh := isPreconnected_Icc.image γ hg.cont
  have hs : γ '' Icc 0 T ⊆ Cᶜ := by
    rintro _ ⟨s,hs,rfl⟩
    exact fun he => h ((along hc hg hs).mp he)
  have hp : p ∈ γ '' Icc 0 T := ⟨0,left_mem_Icc.mpr (ht.1.trans ht.2),hg.1⟩
  have ht' := mem_image_of_mem γ ht
  exact ⟨Collar.propagate hh hs ht' hp,Collar.propagate hh hs hp ht'⟩

theorem stays (hc : PeriodicOrbit song.field C) (hd : PeriodicOrbit song.field D)
    (hg : Segment song.field.eval p T γ) (hp : p ∈ band C D) : MapsTo γ (Icc 0 T) (band C D) := by
  intro t ht
  exact ⟨hp.1.imp (along hc hg ht).mpr (stays_inside hc hg ht).mpr,
    fun h => hp.2 ((stays_inside hd hg ht).mp h)⟩

end Charts.ReturnOrigin
end PositiveCycles
