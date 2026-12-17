/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.AxisRanges
public import PositiveCycles.Coverage.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The diagonal contributes strictly less than one full turn

Write the complex quadratic as a product of two affine functions.
If it has lower degree, allow a constant factor. Neither factor can
vanish on the path. The sum of their lifted logarithms and the given
lift differ by a constant, so their increments agree.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Triangle
open scoped unitInterval

theorem diagonal_polynomial (f : Field) (R : ℝ) :
    ∃ A B C : ℂ, ∀ t : I, value f (diagonal R t) =
      A * (t : ℝ)^2 + B * (t : ℝ) + C := by
  let a : Point := (R, 0)
  let v : Point := (-R, R)
  refine ⟨(f.P.top v : ℂ) + (f.Q.top v : ℂ)*Complex.I,
    (f.P.slope a v : ℂ) + (f.Q.slope a v : ℂ)*Complex.I, value f a, ?_⟩
  intro t
  change value f (a + (t : ℝ) • v) = _
  simp only [value, Quad.along, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem root_square (z : ℂ) : ∃ w : ℂ, w^2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
  rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

theorem two_factors (A B C : ℂ) :
    ∃ u v p q : ℂ, ∀ z : ℂ, A*z^2 + B*z + C = (u + z*v) * (p + z*q) := by
  by_cases hA : A = 0
  · exact ⟨C, B, 1, 0, fun z => by rw [hA]; ring⟩
  obtain ⟨w, hw⟩ := root_square (B^2 - 4*A*C)
  refine ⟨B + w, 2*A, (B - w)/(4*A), 1/2, fun z => ?_⟩
  field_simp
  ring_nf
  rw [hw]
  ring

variable {f : Field} {R : ℝ} {b l d : C(I, ℂ)}

theorem diagonal_change {a : ℂ} (hd : Branch f (diagonal R) a d) :
    |(d 1).im - (d 0).im| < 2*π := by
  obtain ⟨A, B, C, he⟩ := diagonal_polynomial f R
  obtain ⟨u, v, p, q, hf⟩ := two_factors A B C
  have h (t : I) : Complex.exp (d t) =
      (u + (t : ℝ)*v) * (p + (t : ℝ)*q) := by rw [hd.2, he, hf]
  have hn (t : I) : u + (t : ℝ)*v ≠ 0 ∧ p + (t : ℝ)*q ≠ 0 := by
    rw [← mul_ne_zero_iff, ← h]
    exact Complex.exp_ne_zero _
  obtain ⟨k, hk⟩ := log_path (by fun_prop) (fun t => (hn t).1)
  obtain ⟨j, hj⟩ := log_path (by fun_prop) (fun t => (hn t).2)
  have eq := increment_eq d.continuous (k.continuous.add j.continuous)
    (fun t => by rw [Pi.add_apply, Complex.exp_add, hk, hj, h]) 0 1
  have ei := congrArg Complex.im eq
  simp only [Pi.add_apply, Complex.sub_im, Complex.add_im] at ei
  have ha := abs_lt.mp (segment_change hk)
  have hb := abs_lt.mp (segment_change hj)
  rw [abs_lt]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem total_change (hr : 0 < R) (hf : Faces f)
    (hb : Branch f (bottom R) (Complex.log (value f 0)) b)
    (hd : Branch f (diagonal R) (b 1) d)
    (hl : Branch f (left R) (Complex.log (value f 0)) l) :
    (d 1).im - (l 1).im < 4*π := by
  have h := (abs_lt.mp (diagonal_change hd)).2
  rw [hd.1] at h
  linarith [axes_change hr hf hb hl, pi_pos]

end Coverage
end PositiveCycles
