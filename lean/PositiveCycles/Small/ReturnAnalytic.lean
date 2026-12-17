/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Return
public import PositiveCycles.SectionBase
public import PositiveCycles.Windows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-! # Analyticity of the first return without assuming a periodic solution -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open LocalFlow
open scoped ContDiff

variable {s : ℝ}

theorem axis_regular (hs : 0 < s) : 0 < (song.field.eval (s,0)).2 := by
  rw [field]
  simp only [Q,mul_zero,sub_zero]
  positivity

def track (u : ℝ × ℝ) := path u.1 u.2

theorem track_smooth (hs : s ∈ starts) : ContDiffAt ℝ ω track (s,time s) := by
  let k := fun q : ℝ × ℝ => (song.field.coeffs,(q.1,(0:ℝ)),q.2)
  have hc : ContDiff ℝ ω k := by unfold k; fun_prop
  exact (ready hs (Ioo_subset_Icc_self (hit hs).1)).1.comp (s,time s) (f := k) hc.contDiffAt

theorem time_smooth (hs : s ∈ starts) : ContDiffAt ℝ ω time s := by
  have hd : HasDerivAt (fun t => (track (s,t)).2)
      (song.field.eval (path s (time s))).2 (time s) :=
    Examples.vel_snd (path_deriv hs (hit hs).1)
  have hn : (song.field.eval (path s (time s))).2 ≠ 0 := by
    rw [endpoint hs]
    exact (axis_regular (ret_pos hs)).ne'
  obtain ⟨τ,hτ,hsm,hz,_⟩ := Section.implicit_time (track_smooth hs).snd hd hn
  apply hsm.congr_of_eventuallyEq
  have ht : ∀ᶠ u in 𝓝 s, τ u ∈ Ioo (0:ℝ) 8 :=
    hsm.continuousAt.eventually (isOpen_Ioo.mem_nhds (hτ.symm ▸ (hit hs).1))
  have hc : ContinuousAt (fun u => (track (u,τ u)).1) s := by
    have he : ContinuousAt track (s,τ s) := by rw [hτ]; exact (track_smooth hs).continuousAt
    exact (he.comp (f := fun u => (u,τ u)) (continuousAt_id.prodMk hsm.continuousAt)).fst
  have hp : 0 < (track (s,τ s)).1 := by rw [hτ]; exact ret_pos hs
  filter_upwards [isOpen_Ioo.mem_nhds hs,ht,hz,hc.eventually (lt_mem_nhds hp)] with u hu h₁ h₂ h₃
  exact (time_eq hu ⟨h₁,h₃,h₂.trans (hit hs).2.2⟩).symm

theorem ret_smooth (hs : s ∈ starts) : ContDiffAt ℝ ω ret s :=
  ((track_smooth hs).comp s (f := fun u => (u,time u))
    (contDiffAt_id.prodMk (time_smooth hs))).fst

def displacement (s : ℝ) := ret s - s

theorem analytic_displacement : AnalyticOnNhd ℝ displacement starts :=
  fun _ hs => ((ret_smooth hs).sub contDiffAt_id).analyticAt

end Charts.Small
end PositiveCycles
