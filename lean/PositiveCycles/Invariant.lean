/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Isocline
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Scalar uniqueness on an invariant straight isocline -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open scoped NNReal

theorem Line.derivative {γ : ℝ → Point} {t : ℝ} {v : Point}
    (h : HasDerivAt γ v t) (l : Line) :
    HasDerivAt (fun s => l.eval (γ s)) (l.linear v) t := by
  have h₁ : HasDerivAt (fun s => (γ s).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h₂ : HasDerivAt (fun s => (γ s).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  exact ((h₁.const_mul l.a).fun_add (h₂.const_mul l.b)).add_const l.c

theorem Line.continuous_eval (l : Line) : Continuous l.eval := by
  unfold Line.eval Line.linear
  fun_prop

theorem Line.multiple {l : Line} {w : Point} (hne : w ≠ 0) (h : l.linear w = 0) :
    ∃ a : ℝ, ∀ z, l.linear z = a * cross z w := by
  unfold Line.linear at h
  by_cases hv : w.2 = 0
  · have hu : w.1 ≠ 0 := fun hz => hne (Prod.ext hz hv)
    have ha : l.a = 0 := (mul_eq_zero.mp (by simpa [hv] using h : l.a * w.1 = 0)).resolve_right hu
    refine ⟨-l.b / w.1, fun z => ?_⟩
    rw [Line.linear, cross, ha, hv]
    field_simp
    ring
  · refine ⟨l.a / w.2, fun z => ?_⟩
    rw [Line.linear, cross]
    field_simp
    linear_combination z.2 * h

theorem scalar_invariant {f : Field} {C : Orbit} {l : Line} {g : Point → ℝ}
    (hc : PeriodicOrbit f C) (hg : Continuous g)
    (he : ∀ z, l.linear (f.eval z) = g z * l.eval z)
    {x : Point} (hx : x ∈ C) (hz : l.eval x = 0) : ∀ y ∈ C, l.eval y = 0 := by
  obtain ⟨K, hk⟩ := hc.compact.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨γ, hγ, hr, hd⟩ := hc.rebase hx
  let c (t : ℝ) := g (γ t)
  have hL (t : ℝ) : LipschitzOnWith K.toNNReal (fun u : ℝ => c t * u) univ := by
    have hb : ‖c t‖₊ ≤ K.toNNReal := by
      apply NNReal.coe_le_coe.mp
      exact (hk (γ t) (by rw [← hr]; exact mem_range_self t)).trans (Real.le_coe_toNNReal _)
    exact ((lipschitzWith_smul (c t) : LipschitzWith ‖c t‖₊ (fun u : ℝ => c t * u)).weaken hb).lipschitzOnWith
  have hD (t : ℝ) : HasDerivAt (fun s => l.eval (γ s)) (c t * l.eval (γ t)) t := by
    have hh := l.derivative (hd t)
    rwa [he] at hh
  have hzero : (fun s => l.eval (γ s)) = fun _ => (0 : ℝ) := by
    apply ODE_solution_unique_univ (v := fun t u => c t * u) (s := fun _ => univ)
      (t₀ := 0) hL (fun t => ⟨hD t, mem_univ _⟩)
    · intro t
      exact ⟨by simpa using (hasDerivAt_const t (0 : ℝ)), mem_univ _⟩
    · simpa only [hγ] using hz
  intro y hy
  rw [← hr] at hy
  obtain ⟨t, rfl⟩ := hy
  exact congrFun hzero t

end PositiveCycles
