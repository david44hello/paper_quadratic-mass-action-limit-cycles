/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Calculus
public import PositiveCycles.Examples.Multiplier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The energy identity on a single open half-line -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

open Examples MeasureTheory

variable {f : Field} {a x T : ℝ}

def potential (f : Field) (a x : ℝ) := ∫ u in a..x, force f u

theorem potential_deriv (f : Field) (hx : 0 < a*x) :
    HasDerivAt (potential f a) (force f x) x := by
  have hn := right_ne_zero_of_mul hx.ne'
  have hc : ContinuousOn (force f) (Set.uIcc a x) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply force_cont
    rw [mem_uIcc] at ht
    rcases mul_pos_iff.mp hx with h|h <;> rcases ht with ht|ht <;>
      intro he <;> linarith [ht.1,ht.2,h.1,h.2]
  exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter (isOpen_ne_fun continuous_id continuous_const)
      (fun _ h => force_cont f h) x hn) (force_cont f hn)

def energy (f : Field) (a : ℝ) (z : Point) := potential f a z.1 + z.2^2/2

theorem energy_deriv {z : ℝ → Point} {t : ℝ} (hx : 0 < a*(z t).1)
    (hd : HasDerivAt z ((z t).2,-force f (z t).1 - damp f (z t).1*(z t).2) t) :
    HasDerivAt (energy f a ∘ z) (-damp f (z t).1*(z t).2^2) t := by
  convert! ((potential_deriv f hx).comp t (vel_fst hd)).add
    (((vel_snd hd).pow 2).div_const 2) using 1
  norm_num
  ring

theorem periodic_mono {E D : ℝ → ℝ} (hT : 0 < T) (he : Function.Periodic E T)
    (hd : ∀ t, HasDerivAt E (D t) t) (hp : ∀ t, 0 ≤ D t) (t : ℝ) : D t = 0 := by
  have hm : Monotone E :=
    monotone_of_deriv_nonneg (fun r => (hd r).differentiableAt) (fun r => by rw [(hd r).deriv]; exact hp r)
  have hh : IsLocalMax E t := by
    filter_upwards [gt_mem_nhds (lt_add_of_pos_right t hT)] with r hr
    exact (hm (le_of_lt (show r < t+T from hr))).trans_eq (he t)
  exact hh.hasDerivAt_eq_zero (hd t)

end Cherkas
end PositiveCycles
