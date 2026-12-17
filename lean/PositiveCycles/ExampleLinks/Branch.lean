/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ExampleLinks.Section
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Analytic continuation of a hyperbolic cycle in the eight independent rates -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Section LocalFlow Examples
open scoped ContDiff

theorem base_traversal {f : Field} {S : Orbit} (h : Hyperbolic f S) :
    ∃ γ T, Stability.Traversal f γ T ∧ range γ = S ∧
      Real.exp (logMultiplier f γ T) - 1 ≠ 0 := by
  have hr : ∃ P d, Stability.FirstReturn f S P d := by
    rcases h with hr|ha
    · obtain ⟨P,d,hp,_⟩ := (Stability.repelling hr).1
      exact ⟨P,d,hp⟩
    · obtain ⟨P,d,hp,_⟩ := (Stability.attracting ha).1
      exact ⟨P,d,hp⟩
  obtain ⟨_,_,γ,T,hγ,he,hl,hn,rfl,_,_,_,hd,_⟩ := hr
  exact ⟨γ,T,⟨hγ,hn,hl⟩,he,hd⟩

theorem rate_branch {r₀ : Rates} {S V : Orbit} (h : Hyperbolic (varying r₀) S)
    (ho : IsOpen V) (hv : S ⊆ V) :
    ∃ x ∈ S, ∃ R > 0, ∃ (D : Rates → ℝ → ℝ) (σ : Rates → ℝ),
      σ r₀ = 0 ∧ ContDiffAt ℝ ω σ r₀ ∧
      ContDiffAt ℝ ω (fun y : Rates × ℝ => D y.1 y.2) (r₀,0) ∧
      (∃ d ≠ 0, HasDerivAt (D r₀) d 0) ∧
      (∀ᶠ y : Rates × ℝ in 𝓝 (r₀,0),
        ReturnsIn (varying y.1) x R y.2 (D y.1 y.2) V ∧ (D y.1 y.2 = 0 ↔ y.2 = σ y.1)) ∧
      ∀ᶠ r in 𝓝 r₀, IsolatedZero (D r) (σ r) ∧ ∃ C, LimitCycle (varying r) C ∧
        C ⊆ V ∧ point x (σ r) ∈ C := by
  obtain ⟨γ,T,hγ,rfl,hd⟩ := base_traversal h
  obtain ⟨τ,ht⟩ := select_time hγ.orbit hγ.down
  let D (r : Rates) := delta (γ 0) τ (varying r)
  let F (y : Rates × ℝ) := D y.1 y.2
  let c (y : Rates × ℝ) := ((varying y.1).coeffs,y.2)
  have hc : ContDiff ℝ ω c := (rate_coords.comp contDiff_fst).prodMk contDiff_snd
  have hf : ContDiffAt ℝ ω F (r₀,0) :=
    ((ht.result_smooth hγ.orbit).comp (r₀,0) (f := c) hc.contDiffAt).sub contDiffAt_snd
  have hzero : F (r₀,0) = 0 := (sub_zero _).trans (ht.fixed hγ.orbit)
  have hs : HasDerivAt (D r₀) (Real.exp (logMultiplier (varying r₀) γ T)-1) 0 :=
    (ht.section_derivative hγ.orbit hγ.down).sub (hasDerivAt_id' _)
  obtain ⟨σ,hσ,hsm,_,huniq⟩ := implicit_time hf hs hd
  have he : ∀ᶠ y : Rates × ℝ in 𝓝 (r₀,0), D y.1 y.2 = 0 ↔ y.2 = σ y.1 := by
    filter_upwards [huniq] with y hy
    rw [hzero] at hy
    exact hy.trans eq_comm
  obtain ⟨R,hR,hg⟩ := good_near ht hγ.orbit hγ.least hγ.down ho hv
  obtain ⟨a,⟨ha,ha'⟩,hall⟩ := good_interval hR hg
  have hvary : Tendsto (fun y : Rates × ℝ => (varying y.1,y.2))
      (𝓝 (r₀,0)) (𝓝 (varying r₀,0)) :=
    ((continuous_rates.comp continuous_fst).prodMk continuous_snd).tendsto _
  refine ⟨γ 0,mem_range_self _,R,hR,D,σ,hσ,hsm,hf,⟨_,hd,hs⟩,?_,?_⟩
  · exact ((hvary.eventually hg).mono fun _ hy => hy.hit).and he
  have hl := hsm.continuousAt.tendsto
  rw [hσ] at hl
  filter_upwards [graph_isolated hsm.continuousAt hσ he,(continuous_rates.tendsto r₀).eventually hall,
    hl.eventually (Ioo_mem_nhds (neg_neg_of_pos ha) ha)] with r hz hgood hmem
  exact ⟨hz,cycle_at_zero ha' hgood hmem hz⟩

end ExampleLinks
end PositiveCycles
