/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Chart
public import PositiveCycles.Examples.Transport
public import PositiveCycles.Examples.Multiplier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Conjugacy of the periodic solutions in the two coordinate systems -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

variable {k : ℝ} {F G : Field}

def chartHomeo (h : B k ≠ 0) : Point ≃ₜ Point where
  toFun := chart k
  invFun := chartInv k
  left_inv := chart_left h
  right_inv := chart_right h
  continuous_toFun := by unfold chart; fun_prop
  continuous_invFun := by unfold chartInv; fun_prop

def pull (k : ℝ) (w : Point) : Point := (w.1,2*w.1-k*w.1+B k*w.2)

theorem pull_push (hb : B k ≠ 0) (w : Point) : pull k (push k w) = w := by
  apply Prod.ext
  · rfl
  · simp only [pull,push,mul_div_cancel₀ _ hb]
    ring

theorem inv_deriv (k : ℝ) {γ : ℝ → Point} {w : Point} {t : ℝ} (h : HasDerivAt γ w t) :
    HasDerivAt (fun s => chartInv k (γ s)) (pull k w) t := by
  have hx := vel_fst h
  have hy := vel_snd h
  have ha := hx.add_const (A k)
  exact ha.prodMk (((ha.const_mul 2).sub (hx.const_mul k)).add (hy.const_mul (B k)))

theorem chart_carries (hb : B k ≠ 0) (hf : ∀ z, G.eval (chart k z) = push k (F.eval z)) :
    Carries (chartHomeo hb) F G := by
  intro γ T h
  refine ⟨h.1,h.2.1.comp _,fun t => ?_,?_⟩
  · change HasDerivAt (fun s => chart k (γ s)) (G.eval (chart k (γ t))) t
    rw [hf]
    exact chart_deriv k (h.2.2.1 t)
  · obtain ⟨s,t,hst⟩ := h.2.2.2
    exact ⟨s,t,(chartHomeo hb).injective.ne hst⟩

theorem chart_carries_back (hb : B k ≠ 0)
    (hf : ∀ z, G.eval (chart k z) = push k (F.eval z)) :
    Carries (chartHomeo hb).symm G F := by
  intro γ T h
  refine ⟨h.1,h.2.1.comp _,fun t => ?_,?_⟩
  · have hi := hf (chartInv k (γ t))
    rw [chart_right hb (γ t)] at hi
    have hd := inv_deriv k (h.2.2.1 t)
    rw [hi,pull_push hb] at hd
    exact hd
  · obtain ⟨s,t,hst⟩ := h.2.2.2
    exact ⟨s,t,(chartHomeo hb).symm.injective.ne hst⟩

theorem chart_surrounds (hb : B k ≠ 0) (hf : ∀ z, G.eval (chart k z) = push k (F.eval z))
    {S : Orbit} {z : Point} (hs : Surrounds F S z) :
    Surrounds G (chart k '' S) (chart k z) := by
  refine ⟨?_,inside_image (chartHomeo hb) hs.2⟩
  rw [Equilibrium,hf,show F.eval z = 0 from hs.1]
  simp [push]

theorem trace_inv (hk : k ≠ 0) (w : Point) :
    (eightField k).trace w = baseField.trace (chartInv k w) := by
  simp only [eightField,baseField,Field.trace,Quad.dx,Quad.dy,chartInv]
  linear_combination (cancel_linear k) - w.1*(mixed_term hk)

theorem trace_chart (hk : k ≠ 0) (hb : B k ≠ 0) (z : Point) :
    (eightField k).trace (chart k z) = baseField.trace z := by
  rw [trace_inv hk,chart_left hb z]

end PositiveCycles.Examples
