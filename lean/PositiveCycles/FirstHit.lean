/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ImplicitReturn
public import PositiveCycles.ReturnArc
import Mathlib.Tactic.Linarith

/-! # No premature hit of a sufficiently short transversal -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

/-- Uniformity on an interval whose right endpoint varies continuously. -/
theorem moving_interval {E : Type*} [TopologicalSpace E] {a : E} {b : E → ℝ}
    {P : E → ℝ → Prop} (hb : ContinuousAt b a) (he : b a = T) (hp : 0 < T)
    (h : ∀ t ∈ Icc (0:ℝ) T, ∀ᶠ z : E × ℝ in 𝓝 (a,t), P z.1 z.2) :
    ∀ᶠ y in 𝓝 a, ∀ t ∈ Icc (0:ℝ) (b y), P y t := by
  have hh : ∀ᶠ y in 𝓝 a, ∀ t ∈ Icc (0:ℝ) T, P y (b y*t/T) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t ht
    have hc : ContinuousAt (fun z : E × ℝ => (z.1,b z.1*z.2/T)) (a,t) :=
      continuousAt_fst.prodMk (((hb.comp continuousAt_fst).mul continuousAt_snd).div_const _)
    have hs : Tendsto (fun z : E × ℝ => (z.1,b z.1*z.2/T)) (𝓝 (a,t)) (𝓝 (a,t)) := by
      simpa [he, hp.ne',mul_div_cancel_left₀] using hc.tendsto
    exact hs.eventually (h t ht)
  filter_upwards [hh,hb.eventually (lt_mem_nhds (he.symm ▸ hp : 0 < b a))] with y hy hy'
  intro u hu
  have hm : u*T/b y ∈ Icc (0:ℝ) T :=
    ⟨div_nonneg (mul_nonneg hu.1 hp.le) hy'.le,(div_le_iff₀ hy').mpr
      (by rw [mul_comm T]; exact mul_le_mul_of_nonneg_right hu.2 hp.le)⟩
  have hmul : b y * (u*T/b y) / T = u := by
    rw [mul_div_cancel₀ _ hy'.ne',mul_div_cancel_right₀ _ hp.ne']
  simpa only [hmul] using hy _ hm

namespace Timing
variable {τ : Params → ℝ} {V : Set Point}

theorem passes (ht : Timing f γ T τ) (h : PeriodicSolution f γ T)
    (hshort : ∀ s ∈ Ioo 0 T, γ s ≠ γ 0) (ho : IsOpen V) (hv : range γ ⊆ V) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ y in 𝓝 (start f),
      (∀ t ∈ Icc 0 (τ y), run (γ 0) (y,t) ∈ V) ∧
        ∀ t ∈ Ioo 0 (τ y), ∀ u ∈ Ioo (-R) R, run (γ 0) (y,t) ≠ point (γ 0) u := by
  let P (q : Params × ℝ) (t : ℝ) := run (γ 0) (q.1,t) ∈ V ∧
    (t ∈ Ioo 0 (τ q.1) → run (γ 0) (q.1,t) ≠ point (γ 0) q.2)
  have hu : ∀ᶠ q : Params × ℝ in 𝓝 (start f,0),
      ∀ t ∈ Icc 0 (τ q.1), P q t := by
    refine moving_interval (a := (start f,(0:ℝ))) (b := fun q : Params × ℝ => τ q.1)
      (P := P) (T := T) (ht.smooth.continuousAt.tendsto.comp continuousAt_fst.tendsto)
      ht.base h.1 ?_
    intro t hmem
    let L := fun z : (Params × ℝ) × ℝ => (z.1.1,z.2)
    have hl : Tendsto L (𝓝 ((start f,0),t)) (𝓝 (start f,t)) :=
      (show Continuous L by unfold L; fun_prop).tendsto _
    have hc := (run_smooth h hmem.1).continuousAt.tendsto.comp hl
    have hV : ∀ᶠ z in 𝓝 ((start f,(0:ℝ)),t), run (γ 0) (L z) ∈ V :=
      hc.eventually (ho.mem_nhds (by rw [run_base h]; exact hv (mem_range_self _)))
    rcases hmem.1.eq_or_lt with rfl|h₀
    · filter_upwards [hV,hl.eventually ht.near_start] with z hz hstart
      exact ⟨hz,fun ht' he => ht'.1.ne' (hstart (by have h' := congrArg Prod.snd he; exact h'))⟩
    rcases hmem.2.eq_or_lt with rfl|h₁
    · filter_upwards [hV,hl.eventually ht.near_end] with z hz hend
      exact ⟨hz,fun ht' he => ht'.2.ne (hend (by have h' := congrArg Prod.snd he; exact h'))⟩
    have hp : Tendsto (fun z : (Params × ℝ) × ℝ => point (γ 0) z.1.2)
        (𝓝 ((start f,0),t)) (𝓝 (point (γ 0) 0)) :=
      ((continuous_point _).comp continuous_fst.snd).tendsto _
    have hn : run (γ 0) (start f,t) - point (γ 0) 0 ≠ 0 := by
      rw [run_base h,point_zero]
      exact sub_ne_zero.mpr (hshort _ ⟨h₀,h₁⟩)
    filter_upwards [hV,(hc.sub hp).eventually (compl_singleton_mem_nhds hn)] with z hz hne
    exact ⟨hz,fun _ => sub_ne_zero.mp hne⟩
  obtain ⟨B,hB,J,hJ,hsub⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨R,hr,hs⟩ := Metric.mem_nhds_iff.mp hJ
  refine ⟨R,hr,?_⟩
  filter_upwards [hB] with y hy
  refine ⟨fun t ht' => (hsub (a := (y,0)) ⟨hy,mem_of_mem_nhds hJ⟩ t ht').1,?_⟩
  intro t ht' u hu'
  have hj : u ∈ J := hs (by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hu')
  exact (hsub (a := (y,u)) ⟨hy,hj⟩ t (Ioo_subset_Icc_self ht')).2 ht'

end Timing
end Section
end PositiveCycles
