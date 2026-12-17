/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Propagate
public import PositiveCycles.Flow.Interval
import Mathlib.Tactic.Linarith

/-! # Joint analytic dependence along a periodic solution of a quadratic field -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

variable {G : Field} {γ : ℝ → Point} {T : ℝ}

theorem reachable_near {x : Point} {t : ℝ} (h : Ready (G.coeffs,x,t)) :
    ∀ᶠ q : Field × Point in 𝓝 (G,x), ExistsAt q.1 q.2 t := by
  have hc : Continuous Field.coeffs := continuous_induced_dom
  have hm : Continuous (fun q : Field × Point => (q.1.coeffs,q.2,t)) :=
    (hc.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
  filter_upwards [(hm.tendsto (G,x)).eventually h.2] with q hq
  change ExistsAt (ofCoeffs q.1.coeffs) q.2 t at hq
  rwa [ofCoeffs_coeffs] at hq

theorem uniform_interval (h : PeriodicSolution G γ T) :
    ∃ δ > (0:ℝ), ∀ᶠ q : Field × Point in 𝓝 (G,γ 0),
      flow q.1 q.2 0 = q.2 ∧ ∀ t ∈ Ioo (-δ) (T+δ),
        HasDerivAt (flow q.1 q.2) (q.1.eval (flow q.1 q.2 t)) t := by
  have hc : Continuous (fun t : ℝ => (G.coeffs,γ 0,-t)) := by fun_prop
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), Ready (G.coeffs,γ 0,-t) := by
    have he : Tendsto (fun t : ℝ => (G.coeffs,γ 0,-t)) (𝓝 0) (𝓝 (G.coeffs,γ 0,0)) := by
      simpa using hc.tendsto 0
    exact he.eventually (short_time _ _).eventually
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hd⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  have ht := add_pos h.1 hδ
  refine ⟨δ,hδ,?_⟩
  filter_upwards [reachable_near hd,reachable_near (propagated h (T+δ) ht.le)] with q hl hr
  exact ⟨(initial_at_zero _ _).2,solves_between (neg_neg_of_pos hδ) ht hl hr⟩

end LocalFlow

open LocalFlow

theorem analytic_flow {f : Field} {γ : ℝ → Point} {T : ℝ}
    (h : PeriodicSolution f γ T) : ∃ X, AnalyticFlowAt f γ T X :=
  ⟨flow,fun t _ => reference h t,uniform_interval h,fun t ht => (propagated h t ht.1).1⟩

end PositiveCycles
