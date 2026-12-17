/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.CenterTurn
public import PositiveCycles.Examples.Repeat
public import PositiveCycles.Examples.Focus
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Both branches of a vanishing radial coefficient are centers -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Focal
open Examples Real

open Metric
variable {α β : ℝ} {z v : Point} {γ : ℝ → Point} {r t T : ℝ}

open Turn
namespace Disk

theorem shorter (h : Disk α β r) (hz : z ∈ closedBall (0:Point) r) (hn : z ≠ 0)
    {k : ℝ} (hk : k ∈ Ico (0:ℝ) 1) : integral α β (k • z) < integral α β z := by
  simpa using h.radial_strict hz hn (Ico_subset_Icc_self hk)
    (right_mem_Icc.mpr zero_le_one) hk.2

theorem same_ray (h : Disk α β r) (hz : z ∈ closedBall (0:Point) r) (hn : z ≠ 0)
    (hv : v ∈ closedBall (0:Point) r) (he : integral α β v = integral α β z)
    {k : ℝ} (hk : 0 < k) (hr : v = k • z) : v = z := by
  rcases lt_trichotomy k 1 with hl | hl | hl
  · exact ((h.shorter hz hn ⟨hk.le,hl⟩).ne (hr ▸ he)).elim
  · rwa [hl,one_smul] at hr
  · have hv' : v ≠ 0 := hr.symm ▸ smul_ne_zero hk.ne' hn
    have he' : k⁻¹ • v = z := by rw [hr,inv_smul_smul₀ hk.ne']
    have hh := h.shorter hv hv' ⟨(inv_pos.mpr hk).le,inv_lt_one_of_one_lt₀ hl⟩
    rw [he', he] at hh
    exact lt_irrefl _ hh |>.elim

theorem contains_origin (h : Disk α β r) {C : Orbit} (hc : PeriodicOrbit (system α β) C)
    (hs : C ⊆ closedBall (0:Point) r) : Inside C 0 := by
  obtain ⟨p, hp, hi⟩ := enclosed hc
  by_cases hn : p = 0
  · exact hn ▸ hi
  obtain ⟨s,hs',ht⟩ := hi.hit p hn
  have hb := mem_closedBall_zero_iff.mp (hs ht)
  have hh : p + s • p = (1+s) • p := by rw [add_smul,one_smul]
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+s)] at hb
  have hp' : ‖p‖ ≤ r := by linarith [mul_nonneg hs' (norm_nonneg p)]
  exact (h.no_zero (mem_closedBall_zero_iff.mpr hp') hn hp).elim

theorem periodic (h : Disk α β r) (hz : ‖z‖ < r) (hn : z ≠ 0)
    (hb : ∀ w : Point, ‖w‖ = r → integral α β z < integral α β w) :
    ∃ C, PeriodicOrbit (system α β) C ∧ z ∈ C ∧ C ⊆ closedBall (0:Point) r ∧ Inside C 0 := by
  obtain ⟨γ,hg⟩ := h.long_segment hz hb (4*π)
  have hm : z ∈ closedBall (0:Point) r := mem_closedBall_zero_iff.mpr hz.le
  have hpos := h.positive hm hn
  have hs (u) (hu : u ∈ Icc (0:ℝ) (4*π)) : γ u ∈ closedBall (0:Point) r ∧ γ u ≠ 0 := by
    refine ⟨mem_closedBall_zero_iff.mpr (h.confined hg hz hb hu).le, fun he => ?_⟩
    have hc := h.level_stays hg hz hb hu
    rw [he, integral_zero] at hc
    exact hpos.ne hc
  obtain ⟨s, ht, he⟩ := h.full_angle hg hs
  obtain ⟨k, hk, he'⟩ := after_turn hg ht (fun u hu => (hs u hu).2) he
  have ht' := Ioc_subset_Icc_self ht
  have hh := h.same_ray hm hn (hs s ht').1 (h.level_stays hg hz hb ht') hk he'
  have hg' : Segment (system α β).eval z s γ :=
    ⟨hg.1, fun t hu => hg.2 t (Icc_subset_Icc_right ht.2 hu)⟩
  obtain ⟨η,hη,h₀,hsub⟩ := repeat_segment ht.1 hg' hh (h.no_zero hm hn)
  have ho : PeriodicOrbit (system α β) (range η) := ⟨η,s,hη,rfl⟩
  have hsub' : range η ⊆ closedBall (0:Point) r := by
    refine hsub.trans ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (hs _ (Icc_subset_Icc_right ht.2 hu)).1
  exact ⟨_, ho, ⟨0, h₀⟩, hsub', h.contains_origin ho hsub'⟩

end Disk

theorem center_branches (α β : ℝ) (h : α = 0 ∨ β = -1) : Center (system α β) := by
  refine ⟨by simp [Equilibrium, Field.eval, system, Quad.eval, Prod.mk_zero_zero], ?_⟩
  intro U hu
  obtain ⟨r, hd, hr⟩ := disk_exists h hu
  obtain ⟨b,hb,hb'⟩ := hd.threshold
  have hc : ∀ᶠ z in 𝓝 (0:Point), integral α β z < b :=
    ((integral_cont α β).tendsto 0).eventually (gt_mem_nhds (by rwa [integral_zero]))
  filter_upwards [self_mem_nhdsWithin, hc.filter_mono nhdsWithin_le_nhds,
    (eventually_mem_set.mpr (ball_mem_nhds (0:Point) hd.pos)).filter_mono nhdsWithin_le_nhds]
    with z hz he hz'
  obtain ⟨C,ho,hzC,hs,hi⟩ := hd.periodic (mem_ball_zero_iff.mp hz') hz
    (fun w hw => he.trans_le (hb' w hw))
  exact ⟨C,ho,hzC,hs.trans hr,hi⟩

end Focal
end PositiveCycles
