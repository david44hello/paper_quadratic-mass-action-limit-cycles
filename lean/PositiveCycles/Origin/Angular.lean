/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Wedge
public import PositiveCycles.Examples.NoReversal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The angular velocity is strictly positive on an origin cycle -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

open Examples

def spin (z : Point) := cross z (song.field.eval z)
def linear (z : Point) := z.1^2 + z.2^2 - song.lam*z.1*z.2
def change (z : Point) := z.1*song.field.Q.slope z (song.field.eval z) -
  z.2*song.field.P.slope z (song.field.eval z)

variable {γ : ℝ → Point} {t : ℝ} {C : Orbit} {z : Point}

theorem spin_deriv (h : HasDerivAt γ (song.field.eval (γ t)) t) :
    HasDerivAt (spin ∘ γ) (change (γ t)) t := by
  have hp := Isolation.quad_deriv song.field.P h
  have hq := Isolation.quad_deriv song.field.Q h
  convert ((vel_fst h).mul hq).sub ((vel_snd h).mul hp) using 1
  · rfl
  simp only [change,Field.eval,Function.comp_apply]
  ring

theorem euler (z : Point) :
    z.1 * song.field.Q.slope z z - z.2 * song.field.P.slope z z =
      2*spin z - linear z := by
  simp only [linear,spin,cross,Field.eval,Data.field,Quad.eval,Quad.slope,Quad.dx,Quad.dy]
  ring

theorem tangent (hz : spin z = 0) :
    z.2*change z = -(song.field.eval z).2*linear z := by
  have he := euler z
  rw [hz] at he
  unfold spin cross at hz
  unfold change
  simp only [Quad.slope] at he ⊢
  linear_combination (song.field.eval z).2*he -
    (z.1*song.field.Q.dx z-z.2*song.field.P.dx z)*hz

theorem linear_pos (hx : z.1 ≠ 0) : 0 < linear z := by
  have h := Far.bounds.1
  have h' := Far.bounds.2.1
  unfold linear
  linarith only [sq_pos_of_ne_zero hx,sq_nonneg z.2,
    mul_nonpos_of_nonpos_of_nonneg h'.le (sq_nonneg (z.1+z.2)),
    mul_nonneg (show 0 ≤ 1 + song.lam by linarith) (sq_nonneg z.1),
    mul_nonneg (show 0 ≤ 1 + song.lam by linarith) (sq_nonneg z.2)]

theorem q_factor (z : Point) : (song.field.eval z).2 = z.1*w z := by
  rw [Far.field]
  rfl

theorem sector (hc : C ∈ Nest song.field 0) (hz : z ∈ C) (ha : spin z ≤ 0) :
    -z.1*z.2 ≠ 0 := by
  have hw := w_pos hc hz
  have hne : z ≠ 0 := fun h => hc.2.2.1 (h ▸ hz)
  rw [spin,cross,q_factor] at ha
  intro he
  rcases mul_eq_zero.mp he with he|he
  · have hx := neg_eq_zero.mp he
    have hy : z.2 ≠ 0 := fun h => hne (Prod.ext hx h)
    have hb := below hc hz
    rw [hx,Far.field] at ha
    simp only [Far.P,hx] at ha
    have hl : z.2 < 1 := by rw [hx] at hb; linarith
    linarith [mul_pos (sq_pos_of_ne_zero hy) (sub_pos.mpr hl)]
  · have hx : z.1 ≠ 0 := fun h => hne (Prod.ext h he)
    rw [he] at ha
    linarith [mul_pos (sq_pos_of_ne_zero hx) hw]

theorem spin_pos (hc : C ∈ Nest song.field 0) (hz : z ∈ C) : 0 < spin z := by
  obtain ⟨x,hx,hxC⟩ := horizontal hc.2.2
  have hp : 0 < spin (x,0) := by
    rw [spin,cross,q_factor]
    simpa using mul_pos hx (mul_pos hx (w_pos hc hxC))
  obtain ⟨γ,T,hγ,rfl⟩ := hc.1.1
  obtain ⟨a,ha⟩ := hxC
  obtain ⟨t,rfl⟩ := hz
  have hct := hγ.continuous
  have hh : Continuous (spin ∘ γ) := by
    unfold spin cross Field.eval Quad.eval
    fun_prop
  refine Strip.no_reversal hh (W := fun t => -(γ t).1*(γ t).2)
    (by fun_prop) (hγ.2.1.comp spin) hγ.1 (fun u => spin_deriv (hγ.2.2.1 u))
    (fun u hu => sector hc (mem_range_self u) hu) ?_ ⟨a,by simpa only [Function.comp_apply,ha] using hp⟩ t
  intro u hu
  have hx' := neg_ne_zero.mp (mul_ne_zero_iff.mp (sector hc (mem_range_self u) hu.le)).1
  rw [mul_assoc,tangent hu,q_factor]
  convert mul_pos (mul_pos (sq_pos_of_ne_zero hx') (w_pos hc (mem_range_self u)))
    (linear_pos hx') using 1
  ring

end Charts.Origin
end PositiveCycles
