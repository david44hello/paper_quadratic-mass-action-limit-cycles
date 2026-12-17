/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.ZoomLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The return time is locally unique and all nearby scaled trajectories close -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Magnify
open Set Filter Topology Plane Spin LocalFlow
open scoped ContDiff

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

open Coverage.Transversal

theorem away (d : Accumulation f z) : Tendsto d.r atTop (𝓝[≠] d.base) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨d.r_lim,?_⟩
  by_cases h : ∃ n, d.r n = d.base
  · obtain ⟨m,hm⟩ := h
    filter_upwards [eventually_gt_atTop m] with n hn
    exact fun he => hn.ne' (d.distinct (he.trans hm.symm))
  exact Eventually.of_forall fun n he => h ⟨n,he⟩

theorem nearby_returns (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (d : Accumulation f z) :
    ∃ τ : ℝ → ℝ, τ d.base = d.period ∧ ContDiffAt ℝ ω τ d.base ∧
      (∀ᶠ n in atTop, τ (d.r n) = d.time n) ∧
      ∀ᶠ r in 𝓝 d.base, path f z r (τ r) = up := by
  obtain ⟨g,hg,h₀⟩ := at_limit hf hz d
  have ht : g d.period = g 0 := by simpa using hg.2.1 0
  have hv : cross ((scaled f z d.base).eval (g 0)) up ≠ 0 := by
    rw [h₀]
    exact transversality hf hz _
  obtain ⟨σ,hσ,ha,_,hs⟩ := time_at hg d.duration.le ht hv
  rw [h₀] at hs
  let c := fun r => (scaled f z r).coeffs
  let τ := fun r => σ (c r)
  have hτ : ContDiffAt ℝ ω τ d.base :=
    ha.comp d.base (smooth_coeffs f z).contDiffAt
  have hc := ((smooth_coeffs f z).continuous.tendsto d.base).comp d.r_lim
  have hem : ∀ᶠ n in atTop, τ (d.r n) = d.time n := by
    filter_upwards [(hc.prodMk_nhds d.t_lim).eventually hs] with n hn
    apply hn.mp
    change cross (path f z (d.r n) (d.time n) - up) up = 0
    simp [time_in (fixed hf hz) d n,cross]
  refine ⟨τ,hσ,hτ,hem,?_⟩
  have hm := smooth_position hg d.duration.le
  rw [h₀,← hσ] at hm
  have hx : AnalyticAt ℝ (fun r => path f z r (τ r)) d.base :=
    (hm.comp d.base (f := fun r => (c r,τ r))
      ((smooth_coeffs f z).contDiffAt.prodMk hτ)).analyticAt
  apply (hx.frequently_eq_iff_eventually_eq (analyticAt_const (v := up))).mp
  intro he
  obtain ⟨n,hn,hn'⟩ := (hem.and ((away d).eventually he)).exists
  apply hn'
  rw [hn,time_in (fixed hf hz) d n]

end PositiveCycles.Magnify
