/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Mixed
public import PositiveCycles.Flow.Coordinates
public import PositiveCycles.Coefficient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # A two-parameter deformation of an orbit by its field and initial point -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace Variation

def arc (X : Field → Point → ℝ → Point) (f H : Field) (x v : Point) (z : Point) :=
  X (pencil f H z.1) (SectionPoint x v z.1) z.2

def input (f H : Field) (x v : Point) (z : Point) : Coords × Point × ℝ :=
  ((pencil f H z.1).coeffs,SectionPoint x v z.1,z.2)

theorem coeff_pencil (f H : Field) (s : ℝ) :
    (pencil f H s).coeffs = f.coeffs + s • H.coeffs := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem input_analytic (f H : Field) (x v : Point) : ContDiff ℝ ω (input f H x v) := by
  unfold input SectionPoint
  simp only [coeff_pencil]
  fun_prop

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {X : Field → Point → ℝ → Point}

theorem arc_analytic (hx : AnalyticFlowAt f γ T X) (H : Field) (v : Point)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffAt ℝ ω (arc X f H (γ 0) v) (0,t) := by
  have he : arc X f H (γ 0) v = flowMap X ∘ input f H (γ 0) v := by
    funext z
    simp only [Function.comp_apply,input,flowMap,ofCoeffs_coeffs,arc]
  rw [he]
  apply ContDiffAt.comp _ _ (input_analytic _ _ _ _).contDiffAt
  simpa [input,SectionPoint] using hx.analytic t ht

theorem arc_zero (hx : AnalyticFlowAt f γ T X) (H : Field) (v : Point)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    arc X f H (γ 0) v (0,t) = γ t := by
  simpa [arc,SectionPoint] using hx.agrees t ht

theorem arc_solves (hx : AnalyticFlowAt f γ T X) (H : Field) (v : Point) :
    ∀ᶠ s in 𝓝 (0:ℝ), arc X f H (γ 0) v (s,0) = SectionPoint (γ 0) v s ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (fun u => arc X f H (γ 0) v (s,u))
        ((pencil f H s).eval (arc X f H (γ 0) v (s,t))) t := by
  obtain ⟨δ,hδ,hh⟩ := hx.solves
  have hc : Continuous (fun s => (pencil f H s,SectionPoint (γ 0) v s)) :=
    (continuous_pencil f H).prodMk (by unfold SectionPoint; fun_prop)
  have he : Tendsto (fun s => (pencil f H s,SectionPoint (γ 0) v s))
      (𝓝 0) (𝓝 (f,γ 0)) := by simpa [SectionPoint] using hc.tendsto 0
  filter_upwards [he.eventually hh] with s hs
  exact ⟨hs.1,fun t ht => hs.2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

theorem initial (h : PeriodicSolution f γ T) (hx : AnalyticFlowAt f γ T X)
    (H : Field) (v : Point) : param (arc X f H (γ 0) v) 0 = v := by
  have h₁ := along_first (arc_analytic hx H v (left_mem_Icc.mpr h.1.le))
  have h₂ : HasDerivAt (SectionPoint (γ 0) v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (γ 0)
  exact h₁.unique (h₂.congr_of_eventuallyEq ((arc_solves hx H v).mono fun _ hs => hs.1))

end Variation
end PositiveCycles
