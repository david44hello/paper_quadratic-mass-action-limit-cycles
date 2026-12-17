/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Scale

/-! # An analytic flow germ at time zero for each initial condition -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

def endpoint (X : Paths) := atTime X 1

theorem endpoint_smooth : ContDiff ℝ ω endpoint := by
  let ev : ScalarPath →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (clamp 1)
  have he : endpoint = fun X : Paths => (ev X.1,ev X.2) := rfl
  rw [he]
  fun_prop

def Ready (z : Data) : Prop :=
  ContDiffAt ℝ ω (flowMap flow) z ∧
    ∀ᶠ q in 𝓝 z, ExistsAt (ofCoeffs q.1) q.2.1 q.2.2

theorem Ready.eventually {z : Data} (h : Ready z) : ∀ᶠ q in 𝓝 z, Ready q :=
  (h.1.eventually (by simp)).and (eventually_eventually_nhds.mpr h.2)

theorem short_time (c : Coords) (x : Point) : Ready (c,x,0) := by
  have hf := smooth_equation.contDiffAt (x := ((c,x,0),start x))
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := inverse_at_zero c x
  let ψ := hf.implicitFunction hn hi
  have hd : ContDiffAt ℝ ω ψ (c,x,0) := hf.contDiffAt_implicitFunction hn hi
  have he : ∀ᶠ q in 𝓝 ((c,x,0) : Data), equation (q,ψ q) = 0 := by
    filter_upwards [hf.eventually_apply_implicitFunction hn hi] with q hq
    exact hq.trans (at_zero c x)
  constructor
  · apply (endpoint_smooth.contDiffAt.comp (c,x,0) hd).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    exact (rescale (c := q.1) (x := q.2.1) (h := q.2.2) (X := ψ q) hq).2
  · filter_upwards [he] with q hq
    exact (rescale (c := q.1) (x := q.2.1) (h := q.2.2) (X := ψ q) hq).1

end LocalFlow
end PositiveCycles
