/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Energy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A nonconstant abscissa cannot move only through damping zeros -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

variable {f : Field} {x v : ℝ → ℝ}

theorem zero_rate {g : ℝ → ℝ} {t d : ℝ} (hd : HasDerivAt g d t)
    (h : ∀ᶠ u in 𝓝 t, g u = 0) : d = 0 :=
  hd.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h)

def slope (f : Field) (y : ℝ) := -2*f.Q.xy*y - f.Q.y

theorem moving (hd : ∀ t, HasDerivAt x (v t) t) (hc : Continuous v)
    (hne : ∃ s t, x s ≠ x t) (h₀ : 0 < f.Q.yy) :
    ∃ t, v t ≠ 0 ∧ W2 f (x t) ≠ 0 := by
  obtain ⟨s,t,hst⟩ := hne
  obtain ⟨a,ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! hn
    exact hst (is_const_of_deriv_eq_zero (fun b => (hd b).differentiableAt)
      (fun b => (hd b).deriv.trans (hn b)) s t)
  by_contra! hz
  have h₁ (r : ℝ) (hr : v r ≠ 0) : slope f (x r) = 0 := by
    have hW : HasDerivAt (fun u => W2 f (x u)) (slope f (x r)*v r) r := by
      convert! ((((((hd r).pow 2).const_mul (-f.Q.xy)).sub
        ((hd r).const_mul f.Q.y)).add_const 1).add_const (2*f.Q.yy)) using 1
      norm_num [slope]
      ring
    have hh := zero_rate hW ((hc.continuousAt.eventually_ne hr).mono (fun u hu => hz u hu))
    exact (mul_eq_zero.mp hh).resolve_right hr
  have hs : HasDerivAt (fun u => slope f (x u)) ((-2*f.Q.xy)*v a) a :=
    ((hd a).const_mul (-2*f.Q.xy)).sub_const f.Q.y
  have hh := zero_rate hs ((hc.continuousAt.eventually_ne ha).mono h₁)
  have hb : f.Q.xy = 0 := by linarith [(mul_eq_zero.mp hh).resolve_right ha]
  have hy := h₁ a ha
  have hw := hz a ha
  simp [slope,hb] at hy
  simp [W2,hb,hy] at hw
  linarith

end Cherkas
end PositiveCycles
