/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.FirstHit
import Mathlib.Tactic.Linarith

/-! # First returns on a common section for all nearby data -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

namespace Timing
variable {τ : Params → ℝ} {V : Set Point}

theorem solves (ht : Timing f γ T τ) (h : PeriodicSolution f γ T) :
    ∀ᶠ y in 𝓝 (start f), 0 < τ y ∧
      Turn.Segment (ofCoeffs y.1).eval (point (γ 0) y.2) (τ y)
        (flow (ofCoeffs y.1) (point (γ 0) y.2)) := by
  obtain ⟨b,hb,hsolve⟩ := uniform_interval h
  let A (y : Params) := (ofCoeffs y.1, point (γ 0) y.2)
  have ha : Continuous A := (continuous_ofCoeffs.comp continuous_fst).prodMk
    ((continuous_point _).comp continuous_snd)
  have he : A (start f) = (f,γ 0) := by simp [A,start,ofCoeffs_coeffs]
  have hv := ha.tendsto (start f)
  rw [he] at hv
  have hτ := ht.smooth.continuousAt.tendsto
  rw [ht.base] at hτ
  filter_upwards [hv.eventually hsolve,hτ.eventually
    (Ioo_mem_nhds h.1 (lt_add_of_pos_right T hb))] with y hy hy'
  exact ⟨hy'.1,hy.1,fun t ht => hy.2 t
    ⟨(neg_neg_of_pos hb).trans_le ht.1,ht.2.trans_lt hy'.2⟩⟩

theorem first_hits (ht : Timing f γ T τ) (h : PeriodicSolution f γ T)
    (hshort : ∀ s ∈ Ioo 0 T, γ s ≠ γ 0) (ho : IsOpen V) (hv : range γ ⊆ V) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ y in 𝓝 (start f),
      ReturnsIn (ofCoeffs y.1) (γ 0) R y.2 (result (γ 0) τ y - y.2) V := by
  obtain ⟨R,hR,hits⟩ := ht.passes h hshort ho hv
  have hc := (ht.result_smooth h).continuousAt.abs.tendsto
  rw [ht.fixed h,abs_zero] at hc
  refine ⟨R,hR,?_⟩
  filter_upwards [hits,ht.solves h,ht.endpoint,hc.eventually (gt_mem_nhds hR)] with y hy hs he hb
  refine ⟨τ y,_,hs.1,hs.2,?_,?_,hy.2,hy.1⟩
  · rw [add_sub_cancel]; exact he
  · rw [add_sub_cancel]; exact hb

/-- A fixed point at the original field gives a periodic image in the
specified isolating neighborhood. Its return coordinate must be zero. -/
theorem fixed_unique (f : Field) (γ : ℝ → Point) (R : ℝ)
    (hiso : ∀ D, PeriodicOrbit f D → D ⊆ V → D = range γ)
    (hs : s ∈ Ioo (-R) R) (hn : (f.eval (point (γ 0) s)).2 ≠ 0)
    (hret : ReturnsIn f (γ 0) R s (delta (γ 0) τ f s) V)
    (hd : delta (γ 0) τ f s = 0) : s = 0 := by
  obtain ⟨D,hD,hv,hh⟩ := hret.closed hd hn
  rw [hiso D hD hv] at hh
  have hR : 0 < R := by linarith [hs.1,hs.2]
  exact ((hh 0 ⟨neg_neg_of_pos hR,hR⟩).mp (by rw [point_zero]; exact mem_range_self _)).symm

end Timing
end Section
end PositiveCycles
