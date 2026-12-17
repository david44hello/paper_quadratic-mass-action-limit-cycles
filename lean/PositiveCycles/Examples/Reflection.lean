/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Trapping
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Time reversal exchanges the two annuli -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

variable {F G : Field} {γ : ℝ → Point} {T : ℝ} {S : Orbit}

def reversePath (γ : ℝ → Point) (T t : ℝ) := reflect (γ (T-t))

theorem reflect_injective : Function.Injective reflect :=
  Function.LeftInverse.injective (show Function.LeftInverse reflect reflect from reflect_twice)

theorem reverse_range (γ : ℝ → Point) (T : ℝ) :
    range (reversePath γ T) = reflect '' range γ := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,mem_range_self (T-t),rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨T-t,by simp [reversePath]⟩

theorem reverse_solution (hs : ∀ z, G.eval (reflect z) = F.eval z)
    (h : PeriodicSolution F γ T) : PeriodicSolution G (reversePath γ T) T := by
  refine ⟨h.1,(h.2.1.const_sub T).comp reflect,fun t => ?_,?_⟩
  · have hd : HasDerivAt (fun s => γ (T-s)) (-F.eval (γ (T-t))) t := by
      simpa only [Function.comp_def,neg_one_smul] using
        (h.2.2.1 (T-t)).scomp t ((hasDerivAt_id' t).const_sub T)
    have hx := (vel_fst hd).const_sub 3
    have hy := (vel_snd hd).const_sub 5
    unfold reversePath
    rw [hs]
    simp only [Prod.fst_neg,Prod.snd_neg,neg_neg] at hx hy
    exact hx.prodMk hy
  · obtain ⟨s,t,hst⟩ := h.2.2.2
    exact ⟨T-s,T-t,by simpa only [reversePath,sub_sub_cancel] using reflect_injective.ne hst⟩

theorem reverse_multiplier (ht : ∀ z, G.trace (reflect z) = -F.trace z)
    (γ : ℝ → Point) (T : ℝ) :
    logMultiplier G (reversePath γ T) T = -logMultiplier F γ T := by
  simp only [logMultiplier,reversePath,ht,intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun t => F.trace (γ t)) T,sub_self,sub_zero]

theorem reverse_attracting (iso : MultiplierIsolation)
    (hs : ∀ z, G.eval (reflect z) = F.eval z) (ht : ∀ z, G.trace (reflect z) = -F.trace z)
    (h : Repelling F S) : Attracting G (reflect '' S) := by
  obtain ⟨-,γ,T,hγ,rfl,hp⟩ := h
  have hr := reverse_solution hs hγ
  have hn := (reverse_multiplier ht γ T).trans_lt (neg_neg_of_pos hp)
  rw [← reverse_range γ T]
  exact ⟨iso _ _ _ hr hn.ne,_,_,hr,rfl,hn⟩

theorem trace_reflect (z : Point) : baseField.trace (reflect z) = -baseField.trace z := by
  simp only [baseField,Field.trace,Quad.dx,Quad.dy,reflect]
  ring

theorem second_attracting (iso : MultiplierIsolation) (h : Repelling baseField S) :
    Attracting baseField (reflect '' S) :=
  reverse_attracting iso symmetric trace_reflect h

end PositiveCycles.Examples
