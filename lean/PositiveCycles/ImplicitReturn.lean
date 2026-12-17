/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SectionBase

/-! # Analytic hitting time and the nearby horizontal return coordinate -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

abbrev Params := Coords × ℝ
def start (f : Field) : Params := (f.coeffs,0)
def run (x : Point) (z : Params × ℝ) :=
  flow (ofCoeffs z.1.1) (point x z.1.2) z.2
def finalPoint (x : Point) (τ : Params → ℝ) (a : Params) := run x (a,τ a)
def result (x : Point) (τ : Params → ℝ) (a : Params) := (finalPoint x τ a).1 - x.1
def delta (x : Point) (τ : Params → ℝ) (g : Field) (u : ℝ) := result x τ (g.coeffs,u) - u

theorem run_base (h : PeriodicSolution f γ T) (t : ℝ) :
    run (γ 0) (start f,t) = γ t := by
  simp only [run,start,ofCoeffs_coeffs,point_zero,reference h]

theorem run_smooth (h : PeriodicSolution f γ T) (ht : 0 ≤ t) :
    ContDiffAt ℝ ω (run (γ 0)) (start f,t) := by
  let ι (z : Params × ℝ) := (z.1.1,point (γ 0) z.1.2,z.2)
  have hi : ContDiff ℝ ω ι := by unfold ι point; fun_prop
  have hh : ContDiffAt ℝ ω (flowMap flow) (ι (start f,t)) := by
    simp only [ι,start,point_zero]
    exact (propagated h t ht).1
  exact hh.comp _ hi.contDiffAt

theorem time_near (h : PeriodicSolution f γ T) (ht : 0 ≤ t) (he : γ t = γ 0)
    (hn : (f.eval (γ 0)).2 < 0) :
    ∃ τ : Params → ℝ, τ (start f) = t ∧ ContDiffAt ℝ ω τ (start f) ∧
      (∀ᶠ y in 𝓝 (start f), (finalPoint (γ 0) τ y).2 = (γ 0).2) ∧
      ∀ᶠ z in 𝓝 (start f,t), (run (γ 0) z).2 = (γ 0).2 ↔ τ z.1 = z.2 := by
  have hd : HasDerivAt (fun s => (run (γ 0) (start f,s)).2) (f.eval (γ 0)).2 t := by
    simp only [run_base h]
    simpa only [he] using vel_snd (h.2.2.1 t)
  obtain ⟨τ,hτ,hs,hh,hu⟩ := implicit_time (run_smooth h ht).snd hd hn.ne
  simp only [run_base h t,he] at hh hu
  exact ⟨τ,hτ,hs,hh,hu⟩

structure Timing (f : Field) (γ : ℝ → Point) (T : ℝ) (τ : Params → ℝ) : Prop where
  base : τ (start f) = T
  smooth : ContDiffAt ℝ ω τ (start f)
  hits : ∀ᶠ y in 𝓝 (start f), (finalPoint (γ 0) τ y).2 = (γ 0).2
  near_start : ∀ᶠ z in 𝓝 (start f,(0:ℝ)), (run (γ 0) z).2 = (γ 0).2 → z.2 = 0
  near_end : ∀ᶠ z in 𝓝 (start f,T), (run (γ 0) z).2 = (γ 0).2 → z.2 = τ z.1

theorem select_time (h : PeriodicSolution f γ T) (hn : (f.eval (γ 0)).2 < 0) :
    ∃ τ, Timing f γ T τ := by
  have he : γ T = γ 0 := by simpa using h.2.1 0
  obtain ⟨τ,hτ,hs,hh,hu⟩ := time_near h h.1.le he hn
  obtain ⟨σ,_,_,_,hv⟩ := time_near h le_rfl rfl hn
  refine ⟨τ,hτ,hs,hh,?_,hu.mono fun _ hu he => (hu.mp he).symm⟩
  have hc : Continuous (fun z : Params × ℝ => (z.1,(0:ℝ))) := by fun_prop
  filter_upwards [hv,(hc.tendsto (start f,0)).eventually hv] with z hz hzero he'
  have he₀ : (run (γ 0) (z.1,0)).2 = (γ 0).2 := by
    rw [run,(initial_at_zero _ _).2]
    rfl
  exact (hz.mp he').symm.trans (hzero.mp he₀)

namespace Timing
variable {τ : Params → ℝ}

theorem final_smooth (hτ : Timing f γ T τ) (h : PeriodicSolution f γ T) :
    ContDiffAt ℝ ω (finalPoint (γ 0) τ) (start f) := by
  have hr : ContDiffAt ℝ ω (run (γ 0)) (start f,τ (start f)) := by
    rw [hτ.base]
    exact run_smooth h h.1.le
  exact hr.comp (start f) (f := fun a => (a,τ a)) (contDiffAt_id.prodMk hτ.smooth)

theorem final_base (hτ : Timing f γ T τ) (h : PeriodicSolution f γ T) :
    finalPoint (γ 0) τ (start f) = γ 0 := by
  rw [finalPoint, hτ.base, run_base h]
  simpa using h.2.1 0

theorem result_smooth (hτ : Timing f γ T τ) (h : PeriodicSolution f γ T) :
    ContDiffAt ℝ ω (result (γ 0) τ) (start f) :=
  (hτ.final_smooth h).fst.sub contDiffAt_const

theorem fixed (hτ : Timing f γ T τ) (h : PeriodicSolution f γ T) :
    result (γ 0) τ (start f) = 0 := by rw [result,hτ.final_base h,sub_self]

theorem endpoint (hτ : Timing f γ T τ) :
    ∀ᶠ y in 𝓝 (start f), finalPoint (γ 0) τ y = point (γ 0) (result (γ 0) τ y) := by
  filter_upwards [hτ.hits] with y hy
  exact Prod.ext (by simp [point,result]) hy

end Timing
end Section
end PositiveCycles
