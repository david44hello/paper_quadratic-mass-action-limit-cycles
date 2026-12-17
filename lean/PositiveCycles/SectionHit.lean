/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SectionBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Every periodic image sufficiently near a given orbit hits a transverse interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

theorem flow_mem (hc : PeriodicOrbit f C) (hx : x ∈ C) (t : ℝ) : flow f x t ∈ C := by
  obtain ⟨γ,h,hr,hd⟩ := hc.rebase hx
  have ha : Arc f x t γ := ⟨h, fun u _ => hd u⟩
  rw [ha.value,← hr]
  exact mem_range_self _

theorem goes_through (hc : PeriodicOrbit f C) (hx : x ∈ C) {y : Point} (hy : y ∈ C) :
    ∃ (γ : ℝ → Point) (T t : ℝ), PeriodicSolution f γ T ∧ γ 0 = y ∧ 0 ≤ t ∧ γ t = x := by
  obtain ⟨η,T,hη,rfl⟩ := hc
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/T)
  refine ⟨_,T,a-b+n*T,(shifted hη b).1, by simp, ?_, ?_⟩
  · linarith [(div_lt_iff₀ hη.1).mp hn]
  · rw [show a-b+n*T+b = a+n*T by ring, hη.2.1.nat_mul n a]

theorem near_hit (h : PeriodicSolution f γ T) (ht : 0 ≤ t)
    (hx : γ t = point x s) (htr : (f.eval (γ t)).2 ≠ 0) {I : Set ℝ} (hi : I ∈ 𝓝 s) :
    ∀ᶠ y in 𝓝 (γ 0), ∃ u ∈ I, ∃ b, flow f y b = point x u := by
  let F := fun q : Point × ℝ => flow f q.1 q.2
  have hd : ContDiffAt ℝ ω F (γ 0,t) :=
    (propagated h t ht).1.comp (γ 0,t)
      (show ContDiffAt ℝ ω (fun q : Point × ℝ => (f.coeffs,q.1,q.2)) (γ 0,t) by fun_prop)
  have he : HasDerivAt (fun u => (F (γ 0,u)).2) (f.eval (γ t)).2 t := by
    simpa only [F, reference h] using vel_snd (h.2.2.1 t)
  obtain ⟨τ,hτ,hs,hh,_⟩ := implicit_time hd.snd he htr
  have hc : ContinuousAt (fun y => (F (y,τ y)).1-x.1) (γ 0) := by
    have hf : ContinuousAt F (γ 0,τ (γ 0)) := by rw [hτ]; exact hd.continuousAt
    have he : ContinuousAt (fun y => F (y,τ y)) (γ 0) :=
      hf.tendsto.comp (continuousAt_id.tendsto.prodMk_nhds hs.continuousAt.tendsto)
    exact he.fst.sub continuousAt_const
  have h₀ : F (γ 0,t) = point x s := (reference h t).trans hx
  have hi' : I ∈ 𝓝 ((F (γ 0,τ (γ 0))).1-x.1) := by rw [hτ,h₀]; simpa [point] using hi
  filter_upwards [hh,hc.eventually hi'] with y hy hI
  refine ⟨_,hI,τ y,Prod.ext ?_ ?_⟩
  · change (F (y,τ y)).1 = x.1 + ((F (y,τ y)).1 - x.1)
    ring
  · change (F (y,τ y)).2 = (point x s).2
    exact hy.trans (congrArg Prod.snd h₀)

theorem hit_tube (hc : PeriodicOrbit f C) (hx : point x s ∈ C)
    (htr : (f.eval (point x s)).2 ≠ 0) {I : Set ℝ} (hi : I ∈ 𝓝 s) :
    ∃ V : Set Point, IsOpen V ∧ C ⊆ V ∧
      ∀ D, PeriodicOrbit f D → D ⊆ V → ∃ u ∈ I, point x u ∈ D := by
  let hits := {y | ∃ u ∈ I, ∃ b, flow f y b = point x u}
  refine ⟨interior hits,isOpen_interior,?_,?_⟩
  · intro y hy
    obtain ⟨γ,T,t,hγ,rfl,ht,he⟩ := goes_through hc hx hy
    exact mem_interior_iff_mem_nhds.mpr (near_hit hγ ht he (by rw [he]; exact htr) hi)
  · intro D hd hsub
    obtain ⟨y,hy⟩ := hd.nonempty
    obtain ⟨u,hu,b,hb⟩ := interior_subset (hsub hy)
    exact ⟨u,hu,hb ▸ flow_mem hd hy b⟩

end Section
end PositiveCycles
