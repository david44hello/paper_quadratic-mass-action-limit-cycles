/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Reflection
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! # Reversing a field without changing its periodic images -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

def negQuad (f : Quad) : Quad := ⟨-f.c,-f.x,-f.y,-f.xx,-f.xy,-f.yy⟩
def reverseField (F : Field) : Field := ⟨negQuad F.P,negQuad F.Q⟩

theorem reverse_eval (F : Field) (z : Point) : (reverseField F).eval z = -F.eval z := by
  apply Prod.ext <;> simp only [reverseField,Field.eval,Quad.eval,negQuad,Prod.fst_neg,
    Prod.snd_neg] <;> ring

theorem reverse_trace (F : Field) (z : Point) : (reverseField F).trace z = -F.trace z := by
  simp only [reverseField,Field.trace,Quad.dx,Quad.dy,negQuad]
  ring

theorem of_reverse_solution {G : Field} {γ : ℝ → Point} {T : ℝ}
    (h : PeriodicSolution (reverseField G) γ T) :
    PeriodicSolution G (fun s => γ (T-s)) T := by
  refine ⟨h.1,h.2.1.const_sub T,fun t => ?_,?_⟩
  · simpa only [Function.comp_def,neg_one_smul,reverse_eval,neg_neg] using
      (h.2.2.1 (T-t)).scomp t ((hasDerivAt_id' t).const_sub T)
  · obtain ⟨s,t,hst⟩ := h.2.2.2
    exact ⟨T-s,T-t,by simpa only [sub_sub_cancel] using hst⟩

theorem of_reverse_repelling (iso : MultiplierIsolation) {G : Field} {S : Orbit}
    (h : Repelling (reverseField G) S) : Attracting G S := by
  obtain ⟨-,γ,T,hγ,rfl,hp⟩ := h
  have he : range (fun s => γ (T-s)) = range γ := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact mem_range_self (T-t)
    · rintro ⟨t,rfl⟩
      exact ⟨T-t,by simp⟩
  have hn : logMultiplier G (fun s => γ (T-s)) T < 0 := by
    simp only [logMultiplier,reverse_trace,intervalIntegral.integral_neg,neg_pos] at hp
    rw [logMultiplier,intervalIntegral.integral_comp_sub_left (fun t => G.trace (γ t)) T,
      sub_self,sub_zero]
    exact hp
  have hr := of_reverse_solution hγ
  exact ⟨he ▸ iso _ _ _ hr hn.ne,_,_,hr,he,hn⟩

end PositiveCycles.Examples
