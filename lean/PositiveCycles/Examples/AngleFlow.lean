/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Segments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Accumulating an angle along trajectories with continuous dependence -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Turn

open Set Filter Topology MeasureTheory
open scoped NNReal

def extend (T : ℝ) (s : ℝ) := max 0 (min T s)
def angle (ω : Point → ℝ) (γ : ℝ → Point) (T t : ℝ) :=
  ∫ s in (0:ℝ)..t, ω (γ (extend T s))

def liftField (f : Point → Point) (ω : Point → ℝ) (z : Point × ℝ) := (f z.1,ω z.1)

def lifted (ω : Point → ℝ) (γ : ℝ → Point) (T t : ℝ) := (γ t,angle ω γ T t)

variable {f : Point → Point} {ω : Point → ℝ} {S : Set Point} {T : ℝ} {x : Point} {γ : ℝ → Point}

theorem angle_zero (ω : Point → ℝ) (γ : ℝ → Point) (T : ℝ) : angle ω γ T 0 = 0 := by
  simp [angle]

theorem extend_mem (hT : 0 ≤ T) (t : ℝ) : extend T t ∈ Icc 0 T :=
  ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩

theorem Segment.angle_deriv (h : Segment f x T γ)
    (ho : ContinuousOn ω S) (hs : MapsTo γ (Icc 0 T) S) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (angle ω γ T) (ω (γ t)) t := by
  have hc : Continuous (fun s => ω (γ (extend T s))) :=
    (ho.comp h.cont hs).comp_continuous (show Continuous (extend T) by unfold extend; fun_prop)
      (fun s => extend_mem (ht.1.trans ht.2) s)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : extend T t = t := by rw [extend,min_eq_right ht.2,max_eq_right ht.1]
  rw [he] at hd
  exact hd

theorem Segment.lift_deriv (h : Segment f x T γ)
    (ho : ContinuousOn ω S) (hs : MapsTo γ (Icc 0 T) S) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (lifted ω γ T) (liftField f ω (lifted ω γ T t)) t :=
  (h.2 _ ht).prodMk (h.angle_deriv ho hs t ht)

theorem lift_lipschitz (hf : ContDiff ℝ 1 f) (ho : ∀ x ∈ S, ContDiffAt ℝ 1 ω x)
    (hs : IsCompact S) : ∃ L, LipschitzOnWith L (liftField f ω) (Prod.fst ⁻¹' S) := by
  have hl : LocallyLipschitzOn S (fun x => (f x,ω x)) := by
    intro x hx
    obtain ⟨L,U,hU,h⟩ := (hf.contDiffAt.prodMk (ho x hx)).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,h⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hl
  refine ⟨L,LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_⟩
  exact (hL.dist_le_mul z.1 hz w.1 hw).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg)

end Turn

end PositiveCycles.Examples
