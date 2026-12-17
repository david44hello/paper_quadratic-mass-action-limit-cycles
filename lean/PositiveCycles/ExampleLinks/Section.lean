/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Stability
public import PositiveCycles.GoodSection
public import PositiveCycles.Examples.VaryRates
import Mathlib.Tactic.FinCases

/-! # From an isolated return zero to a cycle in a prescribed open set -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Section LocalFlow Examples
open scoped ContDiff

theorem rate_coords : ContDiff ℝ ω (fun r => (varying r).coeffs) := by
  apply ContDiff.prodMk
  all_goals
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Quad.coeffs,varying] <;> fun_prop

theorem continuous_rates : Continuous varying :=
  continuous_induced_rng.mpr rate_coords.continuous

theorem cycle_at_zero {x : Point} {τ : Params → ℝ} {g : Field}
    {r R s : ℝ} {V : Set Point} (hr : r < R)
    (h : ∀ u ∈ Icc (-r) r, Good x τ R V g u) (hs : s ∈ Ioo (-r) r)
    (hz : IsolatedZero (delta x τ g) s) :
    ∃ C, LimitCycle g C ∧ C ⊆ V ∧ point x s ∈ C := by
  have hh := h s (Ioo_subset_Icc_self hs)
  obtain ⟨A,ha,hsub,hsec⟩ := hh.hit.closed hz.1 hh.down
  have hsmall := Ioo_subset_Ioo (neg_le_neg hr.le) hr.le
  obtain ⟨hc,hm⟩ := monotone_return h
  refine ⟨A,?_,hsub,(hsec s (hsmall hs)).mpr rfl⟩
  exact isolated_image ha hs isOpen_Ioo hz hh.down (fun u hu => hsec u (hsmall hu))
    hc hm (fun u hu _ => (h u (Ioo_subset_Icc_self hu)).hit.hit)

theorem graph_isolated {D : Rates → ℝ → ℝ} {σ : Rates → ℝ} {r₀ : Rates}
    (hσ : ContinuousAt σ r₀) (hz : σ r₀ = 0)
    (h : ∀ᶠ y : Rates × ℝ in 𝓝 (r₀,0), D y.1 y.2 = 0 ↔ y.2 = σ y.1) :
    ∀ᶠ r in 𝓝 r₀, IsolatedZero (D r) (σ r) := by
  have ht : Tendsto (fun r => (r,σ r)) (𝓝 r₀) (𝓝 (r₀,0)) := by
    rw [← hz]
    exact tendsto_id.prodMk_nhds hσ.tendsto
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h)] with r hr
  have hh : Tendsto (fun s => (r,s)) (𝓝 (σ r)) (𝓝 (r,σ r)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨hr.self_of_nhds.mpr rfl,?_⟩
  filter_upwards [(hh.eventually hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with s he hne
  exact fun hd => hne (he.mp hd)

end ExampleLinks
end PositiveCycles
