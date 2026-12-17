/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Displacement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # A single closed section interval valid for a neighborhood of fields -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

open Metric
variable {τ : Params → ℝ} {V : Set Point} {R : ℝ}

structure Good (x : Point) (τ : Params → ℝ) (R : ℝ) (V : Set Point) (g : Field) (s : ℝ) : Prop where
  hit : ReturnsIn g x R s (delta x τ g s) V
  down : (g.eval (point x s)).2 ≠ 0
  smooth : ContDiffAt ℝ ω (result x τ) (g.coeffs,s)
  positive : 0 < deriv (fun u => result x τ (g.coeffs,u)) s

theorem good_near (ht : Timing f γ T τ) (h : PeriodicSolution f γ T)
    (hshort : ∀ s ∈ Ioo 0 T, γ s ≠ γ 0) (hn : (f.eval (γ 0)).2 < 0)
    (ho : IsOpen V) (hv : range γ ⊆ V) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ z : Field × ℝ in 𝓝 (f,0), Good (γ 0) τ R V z.1 z.2 := by
  obtain ⟨R,hR,hits⟩ := ht.first_hits h hshort ho hv
  have hs : Continuous (fun z : Field × ℝ => (z.1.coeffs,z.2)) :=
    (coeffs_continuous.comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun z : Field × ℝ => (z.1.eval (point (γ 0) z.2)).2) :=
    (joint_field.comp (continuous_fst.prodMk ((continuous_point _).comp continuous_snd))).snd
  have he : Tendsto (fun z : Field × ℝ => (z.1.coeffs,z.2)) (𝓝 (f,0)) (𝓝 (start f)) :=
    hs.tendsto _
  have hd : ∀ᶠ z : Field × ℝ in 𝓝 (f,0), (z.1.eval (point (γ 0) z.2)).2 ≠ 0 :=
    (hc.continuousAt (x := (f,0))).eventually_ne (by simpa using hn.ne)
  refine ⟨R,hR,?_⟩
  filter_upwards [he.eventually hits,he.eventually (ht.positive_slope h hn),hd] with z hh ha hz
  exact ⟨hh,hz,ha.1,ha.2⟩

theorem good_interval (hR : 0 < R)
    (h : ∀ᶠ z : Field × ℝ in 𝓝 (f,0), Good x τ R V z.1 z.2) :
    ∃ r : ℝ, (0 < r ∧ r < R) ∧ ∀ᶠ g in 𝓝 f, ∀ s ∈ Icc (-r) r, Good x τ R V g s := by
  obtain ⟨A,hA,B,hB,hab⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hB
    (Ioo_mem_nhds (neg_neg_of_pos hR) hR))
  have hlt : ε < R := (he (show ε ∈ closedBall (0:ℝ) ε by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_of_pos hε])).2.2
  refine ⟨ε,⟨hε,hlt⟩,?_⟩
  filter_upwards [hA] with g hg
  intro s hs
  have hm : s ∈ closedBall (0:ℝ) ε := by rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_le]; exact hs
  exact hab (a := (g,s)) ⟨hg,(he hm).1⟩

theorem Good.coefficients (h : Good x τ R V g s) :
    ContinuousAt (fun k => delta x τ k s) g := by
  have he : Continuous (fun k : Field => (k.coeffs,s)) :=
    coeffs_continuous.prodMk continuous_const
  exact (h.smooth.continuousAt.comp (f := fun k : Field => (k.coeffs,s)) he.continuousAt).sub
    continuousAt_const

theorem Good.analytic (h : Good x τ R V g s) : AnalyticAt ℝ (delta x τ g) s := by
  have hu : ContDiff ℝ ω (fun u : ℝ => (g.coeffs,u)) := by fun_prop
  exact ((h.smooth.comp s (f := fun u : ℝ => (g.coeffs,u)) hu.contDiffAt).sub contDiffAt_id).analyticAt

theorem monotone_return (h : ∀ s ∈ Icc (-r) r, Good x τ R V g s) :
    ContinuousOn (fun u => u + delta x τ g u) (Ioo (-r) r) ∧
    MonotoneOn (fun u => u + delta x τ g u) (Ioo (-r) r) := by
  simp only [delta, add_sub_cancel]
  have hc : ContinuousOn (fun u => result x τ (g.coeffs,u)) (Ioo (-r) r) := by
    intro s hs
    exact ((h s (Ioo_subset_Icc_self hs)).smooth.continuousAt.comp
      (f := fun u : ℝ => (g.coeffs,u)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact ⟨hc,(strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc fun u hu =>
    (h u (Ioo_subset_Icc_self (interior_subset hu))).positive).monotoneOn⟩

end Section
end PositiveCycles
