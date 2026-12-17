/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TwoMolecules.Angular
public import PositiveCycles.Examples.FluxVariation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # A smooth weight agreeing in the limit with the reciprocal of xy -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace TwoMolecules

open Examples Examples.Isolation

def u (z : Point) := z.1*z.2
def du (z v : Point) := z.1*v.2+z.2*v.1
def weight (e : ℝ) (z : Point) := u z / (u z^2 + e)
def change (e : ℝ) (z : Point) := (e-u z^2)/(u z^2 + e)^2

def form (f : Field) (e : ℝ) (z d : Point) := weight e z * cross (f.eval z) d
def rate (f : Field) (e : ℝ) (z d v w : Point) :=
  change e z * du z v * cross (f.eval z) d +
    weight e z * (cross (jac f z v) d + cross (f.eval z) w)
def divergence (f : Field) (e : ℝ) (z : Point) :=
  weight e z * f.trace z + change e z * du z (f.eval z)
def numerator (f : Field) (e : ℝ) (z : Point) :=
  u z^2 * (u z * f.trace z - du z (f.eval z)) +
  e * (u z * f.trace z + du z (f.eval z))

variable (f : Field) {e : ℝ}

theorem denom (he : 0 < e) (z : Point) : u z^2+e ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) he).ne'

theorem divergence_eq (he : 0 < e) (z : Point) :
    divergence f e z = numerator f e z / (u z^2+e)^2 := by
  unfold divergence weight change numerator
  have hh := denom he z
  field_simp
  ring

theorem curl (e : ℝ) (z d v w : Point) :
    rate f e z d v w - rate f e z v d w = divergence f e z * cross v d := by
  simp only [rate,divergence,du,cross,jac,Quad.slope,Field.trace,Field.eval]
  ring

theorem weight_smooth (he : 0 < e) : ContDiff ℝ 1 (weight e) := by
  have h : ContDiff ℝ 1 u := by unfold u; fun_prop
  exact h.div (by fun_prop) (denom he)

theorem change_cont (he : 0 < e) : Continuous (change e) := by
  have h : Continuous u := by unfold u; fun_prop
  exact Continuous.div (by fun_prop) (by fun_prop) fun z => pow_ne_zero _ (denom he z)

theorem weight_deriv (he : 0 < e) {x : ℝ → Point} {v : Point} {t : ℝ}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => weight e (x s)) (change e (x t) * du (x t) v) t := by
  have hu : HasDerivAt (fun s => u (x s)) (du (x t) v) t := by
    convert! (vel_fst hx).mul (vel_snd hx) using 1
    unfold du
    ring
  convert! hu.div ((hu.pow 2).add_const e) (denom he _) using 1
  simp only [change,Pi.pow_apply]
  norm_num
  ring

theorem form_deriv (he : 0 < e) {x d : ℝ → Point} {v w : Point} {t : ℝ}
    (hx : HasDerivAt x v t) (hd : HasDerivAt d w t) :
    HasDerivAt (fun s => form f e (x s) (d s)) (rate f e (x t) (d t) v w) t := by
  have hg : HasDerivAt (fun s => f.eval (x s)) (jac f (x t) v) t :=
    (quad_deriv f.P hx).prodMk (quad_deriv f.Q hx)
  exact (weight_deriv he hx).mul (Flux.cross_deriv hg hd)

end TwoMolecules
end PositiveCycles
