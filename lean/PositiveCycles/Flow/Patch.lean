/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.ShortTime
public import PositiveCycles.Flow.Join
import Mathlib.Tactic.Linarith

/-! # Analytic continuation of the flow by concatenating solution segments -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

variable {c : Coords} {x : Point} {s t : ℝ}

def anchor (s : ℝ) (q : Data) : Data := (q.1,q.2.1,s)
def tailStep (s : ℝ) (q : Data) : Data := (q.1,flowMap flow (anchor s q),q.2.2-s)

theorem smooth_anchor (s : ℝ) : ContDiff ℝ ω (anchor s) := by unfold anchor; fun_prop

theorem patch (hs : 0 ≤ s) (ht : s < t) (ha : Ready (c,x,s))
    (hb : Ready (c,flow (ofCoeffs c) x s,t-s)) : Ready (c,x,t) := by
  let z : Data := (c,x,t)
  have hh : ContDiffAt ℝ ω (flowMap flow ∘ anchor s) z :=
    ha.1.comp z (smooth_anchor s).contDiffAt
  have hu : ContDiffAt ℝ ω (tailStep s) z := by
    unfold tailStep
    exact contDiffAt_fst.prodMk (hh.prodMk (contDiffAt_snd.snd.sub contDiffAt_const))
  have he : ∀ᶠ q in 𝓝 z, ExistsAt (ofCoeffs q.1) q.2.1 q.2.2 ∧
      flowMap flow q = flowMap flow (tailStep s q) := by
    have he₁ := ((smooth_anchor s).continuous.tendsto z).eventually ha.2
    have he₂ := hu.continuousAt.eventually hb.2
    have hc : Continuous (fun q : Data => q.2.2) := continuous_snd.snd
    filter_upwards [he₁,he₂,(hc.tendsto z).eventually (lt_mem_nhds ht)] with q h₁ h₂ hq
    have hj := connect (G := ofCoeffs q.1) (x := q.2.1) hs (sub_nonneg.mpr
      (show s < q.2.2 from hq).le) h₁ h₂
    rw [show s + (q.2.2-s) = q.2.2 by ring] at hj
    exact hj
  have hlast : ContDiffAt ℝ ω (flowMap flow) (tailStep s z) := hb.1
  exact ⟨(hlast.comp z hu).congr_of_eventuallyEq (he.mono fun _ h => h.2),
    he.mono fun _ h => h.1⟩

end LocalFlow
end PositiveCycles
