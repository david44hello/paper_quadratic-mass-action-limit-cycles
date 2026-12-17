/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Product
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Orientation of a real linear isomorphism of the plane

Compare its action to that of the first column times the radius, with
conjugation if the determinant is negative. The ratio avoids the
closed negative ray, so its logarithm has zero increment on any loop.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

def signedVector (s : ℝ) (v : Point) := plane (v.1, s*v.2)

def column (f : Field) (p : Point) := plane (f.P.dx p, f.Q.dx p)

theorem slit_of_no_opposite {x y : ℂ} (hy : y ≠ 0)
    (h : ∀ r : ℝ, r ≤ 0 → x ≠ r * y) : x / y ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! he
  exact h _ he.1 ((div_eq_iff hy).mp (Complex.ext rfl he.2))

variable {f : Field} {p z : Point}

theorem column_ne (hd : f.det p ≠ 0) : column f p ≠ 0 := by
  intro he
  have hx : f.P.dx p = 0 := congrArg Complex.re he
  have hy : f.Q.dx p = 0 := congrArg Complex.im he
  exact hd (by simp [Field.det, hx, hy])

theorem signed_ne {s : ℝ} {v : Point} (hs : s ≠ 0) (hv : v ≠ 0) :
    signedVector s v ≠ 0 := by
  intro he
  have hy : s*v.2 = 0 := congrArg Complex.im he
  exact hv (Prod.ext (congrArg Complex.re he) ((mul_eq_zero.mp hy).resolve_left hs))

theorem direction_slit (hd : f.det p ≠ 0) (hz : z ≠ p) :
    derivativeFactor f p z / (column f p * signedVector (Real.sign (f.det p)) (z-p))
      ∈ Complex.slitPlane := by
  let s := Real.sign (f.det p)
  have hs : 0 < s * f.det p := Real.sign_mul_pos_of_ne_zero _ hd
  have hv := signed_ne (left_ne_zero_of_mul hs.ne') (sub_ne_zero.mpr hz)
  apply slit_of_no_opposite (mul_ne_zero (column_ne hd) hv)
  intro r hr he
  by_cases hy : (z-p).2 = 0
  · have eq : derivativeFactor f p z = column f p * signedVector s (z-p) := by
      apply Complex.ext <;> simp [derivativeFactor, Quad.slope, column, signedVector, plane, hy]
    rw [← show derivativeFactor f p z = column f p * signedVector (Real.sign (f.det p)) (z-p)
      from eq] at he
    have he' := mul_right_cancel₀ (factor_ne hd hz) ((one_mul _).trans he)
    have : (1:ℝ) = r := by exact_mod_cast he'
    linarith
  · have hx := congrArg Complex.re he
    have hy' := congrArg Complex.im he
    simp only [column, signedVector, plane, derivativeFactor, Quad.slope, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hx hy'
    have heq : f.det p = r * s * (f.P.dx p ^ 2 + f.Q.dx p ^ 2) := by
      apply mul_right_cancel₀ hy
      unfold Field.det s
      linear_combination f.P.dx p * hy' - f.Q.dx p * hx
    have hle : s * f.det p ≤ 0 := by
      rw [heq, ← mul_assoc, ← mul_assoc, mul_comm s r, mul_assoc r, ← sq]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact hs.not_ge hle

end Coverage
end PositiveCycles
