/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Focus
public import PositiveCycles.Examples.Eliminate
public import PositiveCycles.Examples.BaseCycles
public import PositiveCycles.Examples.Stationary
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-! # All periodic images in the annulus lie strictly inside and are repelling -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter

theorem energy_deriv {γ : ℝ → Point} {s : ℝ}
    (h : HasDerivAt γ (baseField.eval (γ s)) s) :
    HasDerivAt (E ∘ γ) (energyRate (toLocal (γ s)).1 (toLocal (γ s)).2) s := by
  obtain ⟨hu,hv⟩ := local_derivatives h
  rw [(local_equations _).2] at hv
  rw [(local_equations _).1] at hu
  rw [energyRate,energy_direction]
  exact energy_motion hu hv

theorem strict_orbit {S : Orbit} (hs : PeriodicOrbit baseField S) (hS : S ⊆ K) :
    S ⊆ interior K := by
  obtain ⟨γ,T,h,rfl⟩ := hs
  rintro _ ⟨t,rfl⟩
  have hk (s : ℝ) := hS (mem_range_self s)
  have hd := energy_deriv (h.2.2.1 t)
  apply strict_interior _ _ (strict_rim (hk t))
  · apply lt_of_le_of_ne (hk t).1
    intro he
    have hm : IsLocalMin (E ∘ γ) t := Eventually.of_forall fun s =>
      he.symm.trans_le (hk s).1
    exact (inner_rate _ _ (hk t).2.2 he.symm).ne (hm.hasDerivAt_eq_zero hd)
  · apply lt_of_le_of_ne (hk t).2.1
    intro he
    have hm : IsLocalMax (E ∘ γ) t := Eventually.of_forall fun s =>
      ((hk s).2.1).trans_eq he.symm
    exact (outer_rate _ _ (hk t).2.2 he).ne' (hm.hasDerivAt_eq_zero hd)

theorem annular_instability {S : Orbit} (hs : PeriodicOrbit baseField S) (hS : S ⊆ K) :
    Repelling baseField S ∧ Surrounds baseField S p := by
  obtain ⟨z,hz⟩ := enclosed hs
  have hd := focus_det_pos (enclosed_focus hs hz)
  have he : z = p := by
    rcases (equilibria z).mp hz.1 with h|h|h|h
    · exact h
    · have hh := inside_left hS hz.2
      norm_num [h,q] at hh
    · rw [h,saddles.2.2.1] at hd
      linarith [mu_pos]
    · rw [h,saddles.2.2.2] at hd
      linarith [mu_pos]
  subst z
  obtain ⟨γ,T,h,rfl⟩ := hs
  have hp := multiplier_pos h (fun t => hS (mem_range_self t))
  exact ⟨⟨multiplier_isolation _ _ _ h hp.ne',γ,T,h,rfl,hp⟩,hz⟩

end PositiveCycles.Examples
