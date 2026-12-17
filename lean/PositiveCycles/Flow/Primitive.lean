/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Coordinates
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-! # Integration as a bounded linear map on a compact interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

abbrev I := Icc (-2:ℝ) 2
abbrev ScalarPath := C(I,ℝ)
abbrev Paths := ScalarPath × ScalarPath

def clamp := Set.projIcc (-2:ℝ) 2 (by norm_num)

def read (x : ScalarPath) (t : ℝ) := x (clamp t)
def atTime (X : Paths) (t : ℝ) : Point := (read X.1 t,read X.2 t)

theorem read_cont (x : ScalarPath) : Continuous (read x) :=
  x.continuous.comp continuous_projIcc

def integrate (x : ScalarPath) : ScalarPath where
  toFun s := ∫ t in (0:ℝ)..(s:ℝ), read x t
  continuous_toFun := by
    have hc : Continuous (fun s => ∫ t in (0:ℝ)..s, read x t) := by
      apply continuous_iff_continuousAt.mpr
      intro s
      exact (intervalIntegral.integral_hasDerivAt_right ((read_cont x).intervalIntegrable 0 s)
        (read_cont x).stronglyMeasurable.stronglyMeasurableAtFilter
        (read_cont x).continuousAt).continuousAt
    exact hc.comp continuous_subtype_val

def primitive : ScalarPath →L[ℝ] ScalarPath :=
  LinearMap.mkContinuous
    ({ toFun := integrate
       map_add' := by
         intro x y
         ext s
         exact intervalIntegral.integral_add ((read_cont x).intervalIntegrable _ _)
           ((read_cont y).intervalIntegrable _ _)
       map_smul' := by
         intro a x
         ext s
         exact intervalIntegral.integral_smul a (read x) } : ScalarPath →ₗ[ℝ] ScalarPath)
    2 (by
      intro x
      apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2*‖x‖)).mpr
      intro t
      have he : |(t:ℝ)-0| ≤ 2 := by rw [sub_zero,abs_le]; exact t.property
      exact (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t:ℝ)) (f := read x) (fun s _ => x.norm_coe_le_norm (clamp s))).trans
        ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (mul_comm _ _)))

theorem primitive_apply (x : ScalarPath) {s : ℝ} (hs : s ∈ I) :
    read (primitive x) s = ∫ t in (0:ℝ)..s, read x t := by
  rw [read,clamp,Set.projIcc_of_mem _ hs]
  rfl

theorem primitive_deriv (x : ScalarPath) {s : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt (read (primitive x)) (read x s) s := by
  have hc := read_cont x
  apply (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_of_eventuallyEq
  exact (eventually_mem_set.mpr (Icc_mem_nhds hs.1 hs.2)).mono (fun _ ht => primitive_apply x ht)

end LocalFlow
end PositiveCycles
