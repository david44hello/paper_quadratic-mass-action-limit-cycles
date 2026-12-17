/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.OuterRays
public import PositiveCycles.FocusCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Uniqueness of the enclosed equilibrium

The field on the line through two equilibria is a fixed vector times
a quadratic. Outside the two roots, both rays have the same direction
of crossing. A single transverse translation would connect a bounded
complementary component to the exterior.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Collar

variable {f : Field} {C : Orbit} {γ : ℝ → Point} {T : ℝ} {N : Point → Point}

theorem restriction {u : Quad} {p v : Point} (h₀ : u.eval p = 0)
    (h₁ : u.eval (p+v) = 0) (t : ℝ) :
    u.eval (p+t • v) = t*(t-1)*(-u.slope p v) := by
  have h := u.along p v 1
  rw [one_smul, h₁, h₀] at h
  rw [u.along, h₀]
  linear_combination -(t*t)*h

def rotate (w v z : Point) : Point :=
  (w.1*v.1 + w.2*v.2) • z + cross w v • (-z.2,z.1)

theorem rotate_cross (w v z : Point) :
    cross z (rotate w v z) = cross w v * (z.1^2+z.2^2) := by
  simp [rotate, cross]
  ring

theorem rotate_axis (w v : Point) (t : ℝ) :
    rotate w v (t • w) = (t*(w.1^2+w.2^2)) • v := by
  ext <;> simp [rotate, cross] <;> ring

theorem square_pos {z : Point} (hz : z ≠ 0) : 0 < z.1^2+z.2^2 := by
  by_cases h : z.1 = 0
  · have h₂ : z.2 ≠ 0 := fun he => hz (Prod.ext h he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

end Collar

open Collar in
theorem unique_surrounded {f : Field} {C : Orbit} {p q : Point} (hc : PeriodicOrbit f C)
    (hp : Surrounds f C p) (hq : Surrounds f C q) (hfp : Focus f p) : p = q := by
  by_contra hne
  let v := q-p
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have he : p+v = q := by simp [v]
  let w := (-f.P.slope p v, -f.Q.slope p v)
  have hcross : cross w v ≠ 0 := by
    have hw : cross w v = angular f p v := by simp [w, angular, cross]; ring
    rw [hw]
    exact right_ne_zero_of_mul (hfp.angular_sign hv).ne'
  have hw : w ≠ 0 := fun e => hcross (by rw [e]; simp [cross])
  let N := fun z => rotate w v (f.eval z)
  have hN : Continuous N := by unfold N rotate Field.eval Quad.eval; fun_prop
  have hh (z) (hz : z ∈ C) : cross (f.eval z) (N z) ≠ 0 := by
    rw [show N z = rotate w v (f.eval z) from rfl, rotate_cross]
    exact mul_ne_zero hcross (square_pos (hc.regular hz)).ne'
  have hq' : Equilibrium f (p+v) := by rw [he]; exact hq.1
  refine cannot_point_right hc hp.2 (by rw [he]; exact hq.2 : Inside C (p+v)) hv hN hh ?_
  intro t ht
  have hf : f.eval (p + t • v) = (t*(t-1)) • w :=
    Prod.ext (restriction (u := f.P) (congrArg Prod.fst hp.1) (congrArg Prod.fst hq') t)
      (restriction (u := f.Q) (congrArg Prod.snd hp.1) (congrArg Prod.snd hq') t)
  have ht' : 0 < t*(t-1) := by rcases ht with h | h <;> nlinarith
  exact ⟨_, mul_pos ht' (square_pos hw), by unfold N; rw [hf, rotate_axis]⟩

end PositiveCycles
