/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Wing
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The compact radial interval on either side of the selected focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Cherkas

/-- A nonzero direction and a compact interval staying in the same half-plane. -/
structure Ray (f : Field) (a e M : ℝ) : Prop where
  data : Aim f a
  ne : e ≠ 0
  bound : 0 < M
  same : 0 < a*(a+e*M)

variable {f : Field} {a e M r : ℝ}

def atRadius (a e r : ℝ) := a+e*r
def distance (a e x : ℝ) := (x-a)/e

theorem at_distance (he : e ≠ 0) (a x : ℝ) : atRadius a e (distance a e x) = x := by
  rw [atRadius,distance,mul_div_cancel₀ _ he,add_sub_cancel]

namespace Ray

variable (d : Ray f a e M)
include d

theorem side (hr : r ∈ Icc 0 M) : 0 < a * atRadius a e r := by
  rw [atRadius,mul_add,← mul_assoc]
  rcases le_total 0 (a*e) with h|h
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr d.data.nz) (mul_nonneg h hr.1)
  have h₁ := d.same
  rw [mul_add,← mul_assoc] at h₁
  exact h₁.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hr.2 h) _)

theorem off (hr : r ∈ Ioc 0 M) : atRadius a e r ≠ a :=
  fun he => mul_ne_zero d.ne hr.1.ne' (add_eq_left.mp he)

theorem pos (hr : r ∈ Ioc 0 M) : 0 < e * force f (atRadius a e r) := by
  have h := d.data.restoring _ (d.side (Ioc_subset_Icc_self hr)) (d.off hr)
  rw [atRadius,add_sub_cancel_left,mul_assoc,mul_left_comm] at h
  exact pos_of_mul_pos_right h hr.1.le

theorem identity (hr : r ∈ Ioc 0 M) :
    Levels.Z f (atRadius a e r) * (e * force f (atRadius a e r)) =
      (-primitive f a + (primitive f a - primitive f (atRadius a e r))) *
        (-(damp f (atRadius a e r) * e)) := by
  have hv := coeff_id f (d.data.noRoot _ (d.side (Ioc_subset_Icc_self hr)) (d.off hr))
  rw [mul_left_comm,← hv]
  ring

end Ray

def Ray.wing (d : Ray f a e M) : Wing (-primitive f a) where
  M := M
  A r := primitive f a - primitive f (atRadius a e r)
  D r := -(damp f (atRadius a e r) * e)
  B r := e * force f (atRadius a e r)
  G r := potential f a (atRadius a e r)
  Z r := Levels.Z f (atRadius a e r)
  bound := d.bound
  atA := by simp [atRadius]
  atB := by simp [atRadius,force,d.data.root]
  atG := by simp [atRadius,potential]
  dA := by
    intro r hr
    have h : HasDerivAt (atRadius a e) e r := by
      simpa only [mul_one] using! ((hasDerivAt_id' r).const_mul e).const_add a
    exact ((d.data.slope _ (d.side hr)).comp r h).const_sub _
  dG := by
    intro r hr
    have h : HasDerivAt (atRadius a e) e r := by
      simpa only [mul_one] using! ((hasDerivAt_id' r).const_mul e).const_add a
    rw [mul_comm]
    exact (potential_deriv f (d.side hr)).comp r h
  cD := by
    intro r hr
    have h := damp_cont f (right_ne_zero_of_mul (d.side hr).ne')
    exact ((h.comp (f := atRadius a e) (by unfold atRadius; fun_prop)).mul
      continuousAt_const).neg.continuousWithinAt
  cB := by
    intro r hr
    have h := force_cont f (right_ne_zero_of_mul (d.side hr).ne')
    exact (continuousAt_const.mul (h.comp (f := atRadius a e)
      (by unfold atRadius; fun_prop))).continuousWithinAt
  positive := fun _ => d.pos
  coeff := fun _ => d.identity

end Comparison
end PositiveCycles
