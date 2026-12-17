/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.GoodSection
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! # A nonisolated periodic orbit has a neighborhood of periodic points -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

open Examples Section LocalFlow
variable {f : Field} {D : Orbit} {p : Point} {t : ℝ}

theorem flow_back (hd : PeriodicOrbit f D) (hp : flow f p t ∈ D) : p ∈ D := by
  by_cases he : ExistsAt f p t
  · obtain ⟨γ,hg⟩ := he
    rw [hg.value] at hp
    have hr : Arc f (γ t) (-t) (fun u => γ (u+t)) := by
      refine ⟨by simp,fun u hu => ?_⟩
      have hu' : u+t ∈ uIcc 0 t := by
        rcases le_total 0 t with ht|ht
        · rw [uIcc_of_ge (neg_nonpos.mpr ht)] at hu
          rw [uIcc_of_le ht]
          exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
        · rw [uIcc_of_le (neg_nonneg.mpr ht)] at hu
          rw [uIcc_of_ge ht]
          exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
      exact (hg.2 _ hu').comp_add_const u t
    have hx := flow_mem hd hp (-t)
    rwa [hr.value,neg_add_cancel,hg.1] at hx
  rwa [flow,dite_eq_right he] at hp

theorem periodic_section (hd : PeriodicOrbit f D) (hn : ¬ LimitCycle f D) :
    ∃ x ∈ D, (f.eval x).2 ≠ 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      ∃ C, PeriodicOrbit f C ∧ point x s ∈ C := by
  obtain ⟨_,hp⟩ := enclosed hd
  obtain ⟨γ,T,hγ,hr,hv,hshort⟩ := choose_origin hd hp.2
  obtain ⟨τ,ht⟩ := select_time hγ hv
  obtain ⟨R,hR,hg⟩ := good_near ht hγ hshort hv isOpen_univ (subset_univ _)
  obtain ⟨r,⟨hr₁,hr₂⟩,hall⟩ := good_interval hR hg
  have hg' := hall.self_of_nhds
  have hi : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr₁,hr₁⟩
  have h₀ := hg' 0 (Ioo_subset_Icc_self hi)
  have he : delta (γ 0) τ f 0 = 0 := (sub_zero _).trans (ht.fixed hγ)
  have hx : γ 0 ∈ D := hr ▸ mem_range_self _
  have ha : AnalyticOnNhd ℝ (delta (γ 0) τ f) (Icc (-r) r) :=
    fun _ hs => (hg' _ hs).analytic
  have hf : ∃ᶠ s in 𝓝[≠] (0:ℝ), delta (γ 0) τ f s = 0 := by
    by_contra h
    have hz : IsolatedZero (delta (γ 0) τ f) 0 := ⟨he,not_frequently.mp h⟩
    obtain ⟨E,hE,_,hh⟩ := h₀.hit.closed he h₀.down
    have hsub := Ioo_subset_Ioo (neg_le_neg hr₂.le) hr₂.le
    have hE₀ := (hh 0 (hsub hi)).mpr rfl
    rw [point_zero] at hE₀
    have heq : E = D := by
      by_contra hne
      exact disjoint_left.mp (hE.disjoint hd hne) hE₀ hx
    obtain ⟨hc,hm⟩ := monotone_return hg'
    apply hn
    rw [← heq]
    exact isolated_image hE hi isOpen_Ioo hz h₀.down (fun s hs => hh _ (hsub hs))
      hc hm (fun u hu _ => (hg' u (Ioo_subset_Icc_self hu)).hit.hit)
  have hall' := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_Icc (Ioo_subset_Icc_self hi) hf
  refine ⟨γ 0,hx,hv.ne,?_⟩
  filter_upwards [Icc_mem_nhds hi.1 hi.2] with s hs
  have hgs := hg' s hs
  obtain ⟨E,hE,_,hh⟩ := hgs.hit.closed (hall' hs) hgs.down
  exact ⟨E,hE,(hh s ⟨(neg_lt_neg hr₂).trans_le hs.1,hs.2.trans_lt hr₂⟩).mpr rfl⟩

theorem open_orbit (hd : PeriodicOrbit f D) (hn : ¬ LimitCycle f D) (hp : p ∈ D) :
    ∀ᶠ q in 𝓝 p, ∃ C, PeriodicOrbit f C ∧ q ∈ C := by
  obtain ⟨x,hx,htr,hs⟩ := periodic_section hd hn
  obtain ⟨γ,T,t,hγ,h₀,ht,he⟩ := goes_through hd hx hp
  rw [← h₀]
  have hh := near_hit (x := x) (s := 0) hγ ht (by rwa [point_zero])
    (by rwa [he]) (show {s | ∃ C, PeriodicOrbit f C ∧ point x s ∈ C} ∈ 𝓝 0 from hs)
  filter_upwards [hh] with q hq
  obtain ⟨s,⟨C,hC,hx'⟩,b,hb⟩ := hq
  exact ⟨C,hC,flow_back (t := b) hC (hb.symm ▸ hx')⟩

end Charts.Far
end PositiveCycles
