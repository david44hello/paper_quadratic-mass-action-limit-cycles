/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SectionTime
import Mathlib.Tactic.Ring

/-! # Excluding premature returns to a short segment

Near the endpoints uniqueness of the implicit crossing time suffices.
In the open interval the unperturbed trajectory misses the base point.
Compactness gives a common section radius as the time interval varies.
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

private theorem on_cut {x : Point} {z : Coords × ℝ} {r : ℝ}
    (he : position x z = SectionPoint x v r) : cut x v z = 0 := by
  rw [cut, he, SectionPoint, add_sub_cancel_left]
  simp [cross]
  ring

theorem Hit.passes (ht : Hit f γ T v τ) (h : PeriodicSolution f γ T)
    (hs : ∀ t ∈ Ioo 0 T, γ t ≠ γ 0) :
    ∃ R > (0:ℝ), ∀ᶠ y in 𝓝 f.coeffs, ∀ t ∈ Ioo 0 (τ y),
      ∀ r ∈ Ioo (-R) R, position (γ 0) (y,t) ≠ SectionPoint (γ 0) v r := by
  let P (q : Coords × ℝ) (t : ℝ) := t ∈ Ioo 0 (τ q.1) →
    position (γ 0) (q.1,t) ≠ SectionPoint (γ 0) v q.2
  have hu : ∀ᶠ q : Coords × ℝ in 𝓝 (f.coeffs,0), ∀ t ∈ Icc 0 (τ q.1), P q t := by
    refine Section.moving_interval (a := (f.coeffs,(0:ℝ))) (b := fun q : Coords × ℝ => τ q.1)
      (P := P) (T := T) (ht.smooth.continuousAt.tendsto.comp continuousAt_fst.tendsto)
      ht.base h.1 ?_
    intro t hm
    let L := fun z : (Coords × ℝ) × ℝ => (z.1.1,z.2)
    have hl : Tendsto L (𝓝 ((f.coeffs,0),t)) (𝓝 (f.coeffs,t)) :=
      (show Continuous L by unfold L; fun_prop).tendsto _
    rcases hm.1.eq_or_lt with rfl|h₀
    · filter_upwards [hl.eventually ht.early] with z he hz heq
      exact hz.1.ne' (he (on_cut heq))
    rcases hm.2.eq_or_lt with rfl|h₁
    · filter_upwards [hl.eventually ht.late] with z he hz heq
      exact hz.2.ne (he (on_cut heq))
    have hc := (smooth_position h hm.1).continuousAt.tendsto.comp hl
    have hp : Tendsto (fun z : (Coords × ℝ) × ℝ => SectionPoint (γ 0) v z.1.2)
        (𝓝 ((f.coeffs,0),t)) (𝓝 (SectionPoint (γ 0) v 0)) :=
      (show Continuous (fun z : (Coords × ℝ) × ℝ => SectionPoint (γ 0) v z.1.2)
        by unfold SectionPoint; fun_prop).tendsto _
    have hn : position (γ 0) (f.coeffs,t) - SectionPoint (γ 0) v 0 ≠ 0 := by
      simpa [reference_position h, SectionPoint] using sub_ne_zero.mpr (hs t ⟨h₀,h₁⟩)
    filter_upwards [(hc.sub hp).eventually (compl_singleton_mem_nhds hn)] with z hz _
    exact sub_ne_zero.mp hz
  obtain ⟨B,hB,J,hJ,hsub⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨R,hr,hR⟩ := Metric.mem_nhds_iff.mp hJ
  refine ⟨R,hr,?_⟩
  filter_upwards [hB] with y hy t hy' r hr'
  have hj : r ∈ J := hR (by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hr')
  exact hsub (a := (y,r)) ⟨hy,hj⟩ t (Ioo_subset_Icc_self hy') hy'

end Transversal

end Coverage
end PositiveCycles
