/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Comparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A reference primitive for every turn in a fixed strip -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

namespace Strip
variable (d : Strip k T M)

def clipped (k : ℝ → ℝ) (T M x : ℝ) := k (max T (min x M))

include d in
theorem clipped_cont : Continuous (clipped k T M) :=
  d.pos.1.comp_continuous (by fun_prop : Continuous (fun x : ℝ => max T (min x M)))
    (fun _ => ⟨le_max_left _ _,max_le d.lower.le (min_le_right _ _)⟩)

def B (k : ℝ → ℝ) (T M x : ℝ) := ∫ t in (0:ℝ)..x, clipped k T M t

include d in
theorem db (ht : t ∈ Icc T M) : HasDerivAt (B k T M) (k t) t := by
  have hc := d.clipped_cont
  have he : clipped k T M t = k t := by
    rw [clipped,min_eq_left ht.2,max_eq_right ht.1]
  rw [← he]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

include d in
theorem cb : ContinuousOn (B k T M) (Icc T M) :=
  fun _ ht => (d.db ht).continuousAt.continuousWithinAt

include d in
theorem incB : StrictMonoOn (B k T M) (Icc T M) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) d.cb
  intro t ht
  rw [(d.db (interior_subset ht)).deriv]
  exact d.pos.2 _ (interior_subset ht)

end Strip

theorem weight_one (hc : 0 < c) (M t : ℝ) : 1 ≤ weight c M t :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem weight_mono (hc : 0 < c) (hm : m ≤ M) (t : ℝ) : weight c m t ≤ weight c M t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub hm le_rfl))
    (by positivity))

theorem cone {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) :
    x ≤ 2/d * (x^2/2) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hx (hd.le.trans hx)]

end Turns
end PositiveCycles
