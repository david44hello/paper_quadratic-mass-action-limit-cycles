/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coprime.Definitions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Local orbit equivalence in either orientation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coprime

variable {f g : Field} {γ : ℝ → Point} {T : ℝ} {S : Orbit}
variable {w : Point → ℝ}

theorem extend_speed (h : Scaled f g w)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (f.eval (γ t)) t) :
    ∃ v : ℝ → ℝ, Continuous v ∧ ∀ᶠ t in 𝓝 (0:ℝ), v t = w (γ t) := by
  obtain ⟨a,b,hab,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hd
  obtain ⟨l,hl,hl'⟩ := exists_between hab.1
  obtain ⟨r,hr,hr'⟩ := exists_between hab.2
  let c := fun t => max l (min t r)
  have hc : Continuous c := by unfold c; fun_prop
  have hm (t : ℝ) : c t ∈ Ioo a b :=
    ⟨hl.trans_le (le_max_left _ _),max_lt (hl'.trans hab.2) ((min_le_right _ _).trans_lt hr')⟩
  have hγ : Continuous (γ ∘ c) := continuous_iff_continuousAt.mpr fun t =>
    (hi (hm t)).continuousAt.comp hc.continuousAt
  refine ⟨w ∘ (γ ∘ c),h.1.comp hγ,?_⟩
  filter_upwards [Ioo_mem_nhds hl' hr] with t ht
  simp only [Function.comp_apply,c,min_eq_left ht.2.le,max_eq_right ht.1.le]

theorem local_change (h : Scaled f g w) (hn : w (γ 0) ≠ 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (f.eval (γ t)) t) :
    ∃ τ : ℝ → ℝ, ∃ η : ℝ → Point, τ 0 = 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt τ (w (γ t)) t ∧ γ t = η (τ t)) ∧
      ∀ᶠ u in 𝓝 (0:ℝ), HasDerivAt η (g.eval (η u)) u := by
  obtain ⟨v,hv,he⟩ := extend_speed h hd
  let τ := fun t => ∫ r in (0:ℝ)..t, v r
  have hτ (t) : HasStrictDerivAt τ (v t) t := hv.integral_hasStrictDerivAt _ _
  have hz : τ 0 = 0 := intervalIntegral.integral_same
  have hv₀ : v 0 ≠ 0 := he.self_of_nhds.trans_ne hn
  let u := (hτ 0).localInverse τ (v 0) 0 hv₀
  have hl : ∀ᶠ t in 𝓝 (0:ℝ), u (τ t) = t := (hτ 0).eventually_left_inverse hv₀
  refine ⟨τ,γ ∘ u,hz,?_,?_⟩
  · filter_upwards [hl,he] with t ht he'
    exact ⟨he' ▸ (hτ t).hasDerivAt,by rw [Function.comp_apply,ht]⟩
  · rw [← hz,← (hτ 0).map_nhds_eq hv₀,Filter.eventually_map]
    filter_upwards [hd,he,hv.continuousAt.eventually_ne hv₀,eventually_eventually_nhds.mpr hl]
      with t ht he' hn' hl'
    have hu : HasDerivAt u (v t)⁻¹ (τ t) :=
      ((hτ t).to_local_left_inverse hn' hl').hasDerivAt
    have hder : HasDerivAt γ (f.eval (γ t)) (u (τ t)) := by rw [hl'.self_of_nhds]; exact ht
    have hcomp := hder.scomp (τ t) hu
    rw [h.2,← he',inv_smul_smul₀ hn'] at hcomp
    change HasDerivAt (γ ∘ u) (g.eval (γ (u (τ t)))) (τ t)
    rw [hl'.self_of_nhds]
    exact hcomp

end Coprime
end PositiveCycles
