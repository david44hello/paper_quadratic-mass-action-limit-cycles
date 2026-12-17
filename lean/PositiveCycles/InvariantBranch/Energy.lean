/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Normalize
public import PositiveCycles.Examples.Multiplier
public import PositiveCycles.Four.Nonisolation
public import PositiveCycles.Cherkas.Energy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # An energy on each open half-plane and the linear damping coefficient -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Examples

def weight (f : Field) (x : ℝ) := Real.exp (-2*f.Q.yy * Real.log x)
def damping (f : Field) (x : ℝ) := f.Q.y + f.Q.xy*x
def base (f : Field) (x : ℝ) := f.Q.c + f.Q.x*x + f.Q.xx*x^2
def force (f : Field) (x : ℝ) := -weight f x * base f x / x
def potential (f : Field) (a x : ℝ) := ∫ t in a..x, force f t
def energy (f : Field) (a : ℝ) (z : Point) :=
  potential f a z.1 + weight f z.1 * (z.2^2/2)

variable {f : Field} {x a : ℝ} {z : ℝ → Point} {t : ℝ} {v : Point}

theorem weight_pos (f : Field) (x : ℝ) : 0 < weight f x := Real.exp_pos _

theorem weight_deriv (f : Field) (hx : x ≠ 0) :
    HasDerivAt (weight f) (weight f x * (-2*f.Q.yy*x⁻¹)) x :=
  ((Real.hasDerivAt_log hx).const_mul (-2*f.Q.yy)).exp

theorem force_cont (f : Field) (hx : x ≠ 0) : ContinuousAt (force f) x := by
  have hc : Continuous (base f) := by unfold base; fun_prop
  exact ((weight_deriv f hx).continuousAt.neg.mul hc.continuousAt).div continuousAt_id hx

theorem potential_deriv (f : Field) (hx : 0 < a*x) :
    HasDerivAt (potential f a) (force f x) x := by
  have hn := right_ne_zero_of_mul hx.ne'
  have hc : ContinuousOn (force f) (uIcc a x) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply force_cont
    rw [mem_uIcc] at ht
    rcases mul_pos_iff.mp hx with h|h <;> rcases ht with ht|ht <;>
      intro he <;> linarith [ht.1,ht.2,h.1,h.2]
  exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter (isOpen_ne_fun continuous_id continuous_const)
      (fun _ h => force_cont f h) x hn) (force_cont f hn)

theorem energy_deriv (hn : Normal f) (hx : 0 < a*(z t).1) (hd : HasDerivAt z v t) :
    HasDerivAt (energy f a ∘ z)
      (weight f (z t).1 / (z t).1 *
        (cross (f.eval (z t)) v + damping f (z t).1 * (z t).2 * v.1)) t := by
  have h₀ := right_ne_zero_of_mul hx.ne'
  have hp := (potential_deriv f hx).comp t (vel_fst hd)
  have hw := (weight_deriv f h₀).comp t (vel_fst hd)
  convert! hp.add (hw.mul (((vel_snd hd).pow 2).div_const 2)) using 1
  simp only [cross,Field.eval,hn _]
  simp only [Quad.eval,force,base,damping,Function.comp_apply]
  norm_num
  field_simp
  ring

theorem no_flat (hn : Normal f) (hd : ∀ x, damping f x = 0)
    {p : Point} {S : Orbit} (hs : S ∈ Nest f p) (hp : ∀ z ∈ S, 0 < a*z.1) : False := by
  have ho : IsOpen {z : Point | 0 < a*z.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  refine Four.Transverse.impossible (E := energy f a) ?_ ho hs (fun z hz => hp z hz)
  intro γ t v ht hv
  have hx : 0 < a*(γ t).1 := ht
  refine ⟨_,div_ne_zero (weight_pos f (γ t).1).ne' (right_ne_zero_of_mul hx.ne'),?_⟩
  simpa only [hd,zero_mul,add_zero] using energy_deriv hn hx hv

end InvariantBranch
end PositiveCycles
