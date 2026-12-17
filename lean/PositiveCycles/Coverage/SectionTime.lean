/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Displacement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # A section in either orientation through the original point

We vary the field and hold the initial point fixed. The zero locus of
the scalar function defining the section gives a unique nearby hitting
time, both near zero and near one full period.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Transversal

open LocalFlow
open scoped ContDiff

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {v : Point} {τ : Coords → ℝ}

def position (x : Point) (z : Coords × ℝ) := flow (ofCoeffs z.1) x z.2

def cut (x v : Point) (z : Coords × ℝ) := cross (position x z - x) v

theorem reference_position (h : PeriodicSolution f γ T) (t : ℝ) :
    position (γ 0) (f.coeffs,t) = γ t := reference h t

theorem smooth_position (h : PeriodicSolution f γ T) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ ω (position (γ 0)) (f.coeffs,t) := by
  let input := fun z : Coords × ℝ => (z.1,γ 0,z.2)
  have hi : ContDiff ℝ ω input := by unfold input; fun_prop
  exact (propagated h t ht).1.comp (f.coeffs,t) (f := input) hi.contDiffAt

theorem time_at (h : PeriodicSolution f γ T) {t : ℝ} (ht : 0 ≤ t) (he : γ t = γ 0)
    (hv : cross (f.eval (γ 0)) v ≠ 0) :
    ∃ τ : Coords → ℝ, τ f.coeffs = t ∧ ContDiffAt ℝ ω τ f.coeffs ∧
      (∀ᶠ y in 𝓝 f.coeffs, cut (γ 0) v (y,τ y) = 0) ∧
      ∀ᶠ z in 𝓝 (f.coeffs,t), cut (γ 0) v z = 0 ↔ τ z.1 = z.2 := by
  have ha := smooth_position h ht
  have hc : ContDiffAt ℝ ω (cut (γ 0) v) (f.coeffs,t) := by
    unfold cut cross
    fun_prop
  have hd : HasDerivAt (fun s => cut (γ 0) v (f.coeffs,s)) (cross (f.eval (γ 0)) v) t := by
    simp only [cut, reference_position h]
    have hm := Examples.Flux.cross_deriv ((h.2.2.1 t).sub_const (γ 0)) (hasDerivAt_const t v)
    simpa [he,cross] using hm
  have hz : cut (γ 0) v (f.coeffs,t) = 0 := by simp [cut, reference_position h, he, cross]
  simpa only [hz] using Section.implicit_time hc hd hv

structure Hit (f : Field) (γ : ℝ → Point) (T : ℝ) (v : Point) (τ : Coords → ℝ) : Prop where
  base : τ f.coeffs = T
  smooth : ContDiffAt ℝ ω τ f.coeffs
  onLine : ∀ᶠ y in 𝓝 f.coeffs, cut (γ 0) v (y,τ y) = 0
  early : ∀ᶠ z in 𝓝 (f.coeffs,(0:ℝ)), cut (γ 0) v z = 0 → z.2 = 0
  late : ∀ᶠ z in 𝓝 (f.coeffs,T), cut (γ 0) v z = 0 → z.2 = τ z.1

theorem hit_time (h : PeriodicSolution f γ T) (hv : cross (f.eval (γ 0)) v ≠ 0) :
    ∃ τ, Hit f γ T v τ := by
  have he : γ T = γ 0 := by simpa using h.2.1 0
  obtain ⟨τ,hτ,ha,hc,ht⟩ := time_at h h.1.le he hv
  obtain ⟨σ,_,_,_,hs⟩ := time_at h le_rfl rfl hv
  refine ⟨τ,hτ,ha,hc,?_,ht.mono fun _ hz hu => (hz.mp hu).symm⟩
  have hp : Continuous (fun z : Coords × ℝ => (z.1,(0:ℝ))) :=
    continuous_fst.prodMk continuous_const
  filter_upwards [hs,(hp.tendsto (f.coeffs,0)).eventually hs] with z hz hz' he'
  have hi : cut (γ 0) v (z.1,0) = 0 := by
    simp [cut, position, (initial_at_zero _ _).2, cross]
  exact (hz.mp he').symm.trans (hz'.mp hi)

end Transversal

end Coverage
end PositiveCycles
