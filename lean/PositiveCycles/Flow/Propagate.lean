/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Patch
import Mathlib.Tactic.Linarith

/-! # A uniform analytic step size along a compact periodic image -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

variable {G : Field} {γ : ℝ → Point} {T : ℝ}

theorem reference (h : PeriodicSolution G γ T) (t : ℝ) :
    flow G (γ 0) t = γ t := Arc.value (show Arc G (γ 0) t γ from ⟨rfl,fun s _ => h.2.2.1 s⟩)

theorem uniform_step (h : PeriodicSolution G γ T) :
    ∃ b > (0:ℝ), ∀ s ∈ Ioc 0 b, ∀ x ∈ range γ, Ready (G.coeffs,x,s) := by
  apply mem_nhdsGT_iff_exists_Ioc_subset.mp
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply h.compact.eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
    (P := fun s x => Ready (G.coeffs,x,s))
  intro x _
  have hc : Continuous (fun z : ℝ × Point => (G.coeffs,z.2,z.1)) := by fun_prop
  exact (hc.tendsto (0,x)).eventually (short_time G.coeffs x).eventually

theorem propagated (h : PeriodicSolution G γ T) (t : ℝ) (ht : 0 ≤ t) :
    Ready (G.coeffs,γ 0,t) := by
  obtain ⟨b,hb,hstep⟩ := uniform_step h
  obtain ⟨n,hn⟩ := exists_nat_gt (t/b)
  suffices hall : ∀ n : ℕ, ∀ s ∈ Icc (0:ℝ) (n*b), Ready (G.coeffs,γ 0,s) from
    hall n t ⟨ht,((div_lt_iff₀ hb).mp hn).le⟩
  intro m
  induction m with
  | zero =>
    intro s hs
    have he : s = 0 := by simpa using hs
    subst s
    exact short_time _ _
  | succ m ih =>
    intro s hs
    rcases le_or_gt s (m*b) with hle|hlt
    · exact ih s ⟨hs.1,hle⟩
    have hm : 0 ≤ (m:ℝ)*b := by positivity
    apply patch hm hlt (ih _ (right_mem_Icc.mpr hm))
    rw [ofCoeffs_coeffs,reference h]
    have hh := hs.2
    rw [Nat.cast_succ,add_mul,one_mul] at hh
    exact hstep _ ⟨sub_pos.mpr hlt,by linarith⟩ _ (mem_range_self _)

end LocalFlow
end PositiveCycles
