/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Ray
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A nonconstant periodic orbit cannot meet an invariant line -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace ChordZero

open Filter Set

variable {G : Field} {S : Orbit} {l : Line}

theorem not_flat (hs : PeriodicOrbit G S) (hl : l.proper)
    (h : ∀ z ∈ S, l.eval z = 0) : False := by
  let m : Line := ⟨l.b,-l.a,0⟩
  obtain ⟨x,hx,hmin⟩ := hs.compact.exists_isMinOn hs.nonempty m.continuous_eval.continuousOn
  obtain ⟨γ,hγ,hr,hd⟩ := hs.rebase hx
  have hm (t : ℝ) : γ t ∈ S := hr ▸ mem_range_self t
  have h₁ : IsLocalMin (fun t => l.eval (γ t)) 0 :=
    Eventually.of_forall fun t => (h _ (hm 0)).trans_le (h _ (hm t)).ge
  have h₂ : IsLocalMin (fun t => m.eval (γ t)) 0 :=
    Eventually.of_forall fun t => by dsimp only; rw [hγ]; exact hmin (hm t)
  have ha := h₁.hasDerivAt_eq_zero (l.derivative (hd 0))
  have hb := h₂.hasDerivAt_eq_zero (m.derivative (hd 0))
  have hp : 0 < l.a^2 + l.b^2 := by
    rcases hl with hl|hl
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hl) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hl)
  apply hs.regular (hm 0)
  simp only [m,Line.linear] at ha hb
  apply Prod.ext <;> apply mul_left_cancel₀ hp.ne' <;> simp only [Prod.fst_zero,Prod.snd_zero]
  · linear_combination l.a*ha + l.b*hb
  · linear_combination l.b*ha - l.a*hb

theorem normal_one (hl : l.proper) : ∃ n, l.linear n = 1 := by
  rcases hl with ha|hb
  · exact ⟨(l.a⁻¹,0),by simp [Line.linear,ha]⟩
  · exact ⟨(0,l.b⁻¹),by simp [Line.linear,hb]⟩

theorem no_invariant_line (hs : PeriodicOrbit G S) (hl : l.proper)
    (hx : ∃ x ∈ S, l.eval x = 0) (hi : ∀ z, l.eval z = 0 → l.linear (G.eval z) = 0) : False := by
  obtain ⟨n,hn⟩ := normal_one hl
  let p := fun z => z - l.eval z • n
  let k := fun (f : Quad) z => f.top n*l.eval z + f.slope (p z) n
  let g := fun z => l.a*k G.P z + l.b*k G.Q z
  have hc : Continuous g := by
    unfold g k p Quad.slope Quad.dx Quad.dy Line.eval Line.linear
    fun_prop
  have ha (f : Quad) (z : Point) : f.eval z = k f z * l.eval z + f.eval (p z) := by
    have he := f.along (p z) n (l.eval z)
    rw [show p z + l.eval z • n = z from sub_add_cancel _ _] at he
    rw [he]
    unfold k
    ring
  have he (z : Point) : l.linear (G.eval z) = g z * l.eval z := by
    have hz : l.eval (p z) = 0 := by
      simp only [p,Line.eval,Line.linear,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul] at hn ⊢
      linear_combination -(l.a*z.1+l.b*z.2+l.c)*hn
    have h₀ := hi _ hz
    simp only [Line.linear,Field.eval] at h₀ ⊢
    rw [ha G.P z,ha G.Q z]
    unfold g
    linear_combination h₀
  obtain ⟨x,hx,h₀⟩ := hx
  exact not_flat hs hl (scalar_invariant hs hc he hx h₀)

end ChordZero

end PositiveCycles.Examples
