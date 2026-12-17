/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Charts
public import PositiveCycles.Examples.Multiplier
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Homogeneous energy terms with explicit derivative bounds -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

structure Piece (n : ℕ) where
  val : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  dy : ℝ → ℝ → ℝ
  cost : ℝ
  motion : ∀ {x y : ℝ → ℝ} {u v t : ℝ}, HasDerivAt x u t → HasDerivAt y v t →
    HasDerivAt (fun s => val (x s) (y s)) (dx (x t) (y t)*u + dy (x t) (y t)*v) t
  bound : ∀ {x y r : ℝ}, |x| ≤ r → |y| ≤ r → |dx x y| + |dy x y| ≤ cost * r^(n-1)

namespace Piece

variable {n : ℕ}

theorem term_bound (i j : ℕ) (a : ℝ) {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |a*i*x^(i-1)*y^j| ≤ |a| * i*r^(i+j-1) := by
  rcases i with _|i
  · simp
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,Nat.cast_succ,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1),show i+1+j-1 = i+j by omega,pow_add]
  rw [mul_assoc (|a| * _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
    (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity)
    (pow_nonneg ((abs_nonneg _).trans hx) _)) (by positivity)

def term (i j : ℕ) (a : ℝ) : Piece (i+j) where
  val x y := a*x^i*y^j
  dx x y := a*i*x^(i-1)*y^j
  dy x y := a*j*y^(j-1)*x^i
  cost := |a| * (i+j : ℝ)
  motion := by
    intro x y u v t hx hy
    convert ((hx.pow i).const_mul a).mul (hy.pow j) using 1
    simp only [Pi.pow_apply]
    ring
  bound := by
    intro x y r hx hy
    have he := term_bound j i a hy hx
    rw [Nat.add_comm j i] at he
    rw [mul_add,add_mul]
    exact add_le_add (term_bound i j a hx hy) he

def plus (f g : Piece n) : Piece n where
  val x y := f.val x y + g.val x y
  dx x y := f.dx x y + g.dx x y
  dy x y := f.dy x y + g.dy x y
  cost := f.cost + g.cost
  motion := by
    intro x y u v t hx hy
    convert (f.motion hx hy).add (g.motion hx hy) using 1
    ring
  bound := by
    intro x y r hx hy
    refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
    rw [add_add_add_comm,add_mul]
    exact add_le_add (f.bound hx hy) (g.bound hx hy)

def dir (f : Piece n) (x y u v : ℝ) := f.dx x y*u + f.dy x y*v

theorem dir_bound (f : Piece n) {x y u v r w : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hu : |u| ≤ w) (hv : |v| ≤ w) : |f.dir x y u v| ≤ f.cost * r^(n-1)*w := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (f.bound hx hy) ((abs_nonneg _).trans hu))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

end Piece

end Charts.Small
end PositiveCycles
