/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Secants

/-! # An equilibrium lies on an open chord of every periodic image -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Slices ChordZero

theorem chord_zero {G : Field} {S : Orbit} (hs : PeriodicOrbit G S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ t ∈ Ioo (0:ℝ) 1, Equilibrium G (x+t • (y-x)) := by
  obtain ⟨γ,T,h,rfl⟩ := hs
  obtain ⟨P,hp,hm⟩ := least_period h
  have ho : PeriodicOrbit G (range γ) := ⟨γ,P,hp,rfl⟩
  let u := fun (s t : ℝ) => plane (G.eval (γ t + s • (γ 0-γ t)))
  have hc : Continuous (Function.uncurry u) := by
    have hγ := h.continuous
    have hf := G.smooth.continuous
    have hpl := plane_continuous
    unfold Function.uncurry u
    fun_prop
  have hu (s : ℝ) : Function.Periodic (u s) P := by
    intro t
    simp only [u,hp.2.1 t]
  by_contra! hn
  have hz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) : u s t ≠ 0 := by
    intro he
    have heq : G.eval (γ t + s • (γ 0-γ t)) = 0 :=
      plane_injective (show plane _ = plane 0 from he)
    rcases hs.1.eq_or_lt with rfl|hl
    · exact ho.regular (mem_range_self t) (by simpa using heq)
    rcases hs.2.eq_or_lt with rfl|hr
    · exact ho.regular (mem_range_self 0) (by simpa using heq)
    exact hn _ (mem_range_self t) _ (mem_range_self 0) _ ⟨hl,hr⟩ heq
  have hne : plane (G.eval (γ 0)) ≠ 0 := fun he =>
    ho.regular (mem_range_self 0) (plane_injective (show plane _ = plane 0 from he))
  have he := transfer_log hc hu hp.1 zero_le_one hz
  apply tangent_no_log hp hm
  have hh : LogLoop (u 1) P := by simpa [u] using (LogLoop.const (T := P) hne)
  simpa [u] using he.mpr hh

end PositiveCycles.Examples
