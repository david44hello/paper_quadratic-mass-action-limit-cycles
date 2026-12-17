/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Targets
public import PositiveCycles.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A quadratic field has at most two equilibria with nonreal eigenvalues -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

def angular (f : Field) (p v : Point) : ℝ :=
  cross v (f.P.slope p v, f.Q.slope p v)

variable {f : Field} {p q r : Point}

theorem Focus.angular_sign (hp : Focus f p) {v : Point} (hv : v ≠ 0) :
    0 < f.Q.dx p * angular f p v := by
  have hd : 0 < 4*f.det p - f.trace p ^ 2 := sub_pos.mpr hp.2
  have hi : 4 * (f.Q.dx p * angular f p v) =
      (2*f.Q.dx p*v.1 + (f.Q.dy p - f.P.dx p)*v.2)^2 +
      (4*f.det p - f.trace p ^ 2)*v.2^2 := by
    simp only [Field.trace, Field.det, angular, Quad.slope, cross]
    ring
  by_cases h : v.2 = 0
  · have hx : v.1 ≠ 0 := fun hz => hv (Prod.ext hz h)
    have hq : f.Q.dx p ≠ 0 := by
      intro he
      simp only [Field.trace, Field.det, he] at hd
      linarith [sq_nonneg (f.P.dx p - f.Q.dy p)]
    rw [h] at hi
    linarith [sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq) hx)]
  · linarith [sq_nonneg (2*f.Q.dx p*v.1 + (f.Q.dy p - f.P.dx p)*v.2),
      mul_pos hd (sq_pos_of_ne_zero h)]

theorem Quad.slope_sum (u : Quad) (p q : Point) :
    u.slope p (q-p) + u.slope q (q-p) = 2*(u.eval q - u.eval p) := by
  simp only [Quad.slope, Quad.dx, Quad.dy, Quad.eval, Prod.fst_sub, Prod.snd_sub]
  ring

theorem angular_opposite (hp : Equilibrium f p) (hq : Equilibrium f q) :
    angular f q (q-p) = -angular f p (q-p) := by
  have h₁ := f.P.slope_sum p q
  have h₂ := f.Q.slope_sum p q
  rw [show f.P.eval p = 0 from congrArg Prod.fst hp,
    show f.P.eval q = 0 from congrArg Prod.fst hq] at h₁
  rw [show f.Q.eval p = 0 from congrArg Prod.snd hp,
    show f.Q.eval q = 0 from congrArg Prod.snd hq] at h₂
  simp only [angular, cross]
  linear_combination (q-p).1 * h₂ - (q-p).2 * h₁

theorem focus_opposite (hp : Focus f p) (hq : Focus f q) (hne : p ≠ q) :
    (f.Q.dx p < 0 ∧ 0 < f.Q.dx q) ∨ (0 < f.Q.dx p ∧ f.Q.dx q < 0) := by
  have hv := sub_ne_zero.mpr hne.symm
  have h₁ := hp.angular_sign hv
  have h₂ := hq.angular_sign hv
  rw [angular_opposite hp.1 hq.1] at h₂
  rcases mul_pos_iff.mp h₁ with ha | ha <;> rcases mul_pos_iff.mp h₂ with hb | hb
  · linarith [ha.2, hb.2]
  · exact Or.inr ⟨ha.1, hb.1⟩
  · exact Or.inl ⟨ha.1, hb.1⟩
  · linarith [ha.2, hb.2]

theorem at_most_two_foci (hp : Focus f p) (hq : Focus f q) (hr : Focus f r)
    (hne : p ≠ q) : r = p ∨ r = q := by
  by_contra! hn
  have h₁ := focus_opposite hp hq hne
  have h₂ := focus_opposite hr hp hn.1
  have h₃ := focus_opposite hr hq hn.2
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;> linarith

end PositiveCycles
