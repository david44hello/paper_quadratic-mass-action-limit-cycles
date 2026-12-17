/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Weight
public import PositiveCycles.Examples.StrictBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The flux form and its exterior derivative -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Flux

open Isolation

def form (x d : Point) := Real.exp (-potential x)*cross (baseField.eval x) d

def rate (x d v w : Point) :=
  Real.exp (-potential x) *
    (cross (jac baseField x v) d + cross (baseField.eval x) w -
      potentialSlope x v * cross (baseField.eval x) d)

def divergence (x : Point) := Real.exp (-potential x) *
  (baseField.trace x - potentialSlope x (baseField.eval x))

theorem divergence_pos {x : Point} (h : x ∈ K) : 0 < divergence x :=
  mul_pos (Real.exp_pos _) ((by linarith [mu_pos] : 0 < μ/3).trans (strict_base x h).2.2.2)

theorem cross_deriv {x y : ℝ → Point} {a b : Point} {t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) :
    HasDerivAt (fun u => cross (x u) (y u)) (cross a (y t) + cross (x t) b) t := by
  convert ((vel_fst hx).mul (vel_snd hy)).sub ((vel_snd hx).mul (vel_fst hy)) using 1
  · rfl
  unfold cross
  ring

theorem form_deriv {x d : ℝ → Point} {v w : Point} {t : ℝ}
    (hx : HasDerivAt x v t) (hd : HasDerivAt d w t) :
    HasDerivAt (fun u => form (x u) (d u)) (rate (x t) (d t) v w) t := by
  obtain ⟨hu,hv⟩ := local_derivatives hx
  have hp : HasDerivAt (potential ∘ x) (potentialSlope (x t) v) t := phi_motion hu hv
  have hg : HasDerivAt (baseField.eval ∘ x) (jac baseField (x t) v) t :=
    (quad_deriv baseField.P hx).prodMk (quad_deriv baseField.Q hx)
  convert hp.neg.exp.mul (cross_deriv hg hd) using 1
  · rfl
  simp only [rate,Pi.neg_apply,Function.comp_apply]
  ring

theorem curl (x d v w : Point) :
    rate x d v w - rate x v d w = divergence x * cross v d := by
  simp only [rate,divergence,cross,jac,Quad.slope,Field.trace,potentialSlope]
  ring

end Flux

end PositiveCycles.Examples
