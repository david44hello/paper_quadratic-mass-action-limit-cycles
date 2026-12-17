/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Terms
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Differentiating the local polynomial along arbitrary curves -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Energy

def value (x y : ℝ) := R x y + v*(x*y) + H3.val x y + H4.val x y + H5.val x y + H6.val x y
def E (z : Point) := value z.1 z.2
def r2 (z : Point) := R z.1 z.2
def tail (x y a b : ℝ) :=
  H3.dir x y a b + H4.dir x y a b + H5.dir x y a b + H6.dir x y a b
def diff (x y a b : ℝ) :=
  2*x*a + 2*y*b + v*(a*y+x*b) + tail x y a b
def err (x y : ℝ) :=
  H6.dir x y (p x y) (q x y) + tail x y (v*x) 0 + v*(v*x*y + p x y*y + x*q x y)
def rate (z : Point) := (v - u/2*r2 z + k6*(r2 z)^2)*r2 z + err z.1 z.2

theorem identity (x y : ℝ) :
    diff x y (v*x + y + p x y) (-x + q x y) = rate (x,y) := by
  have h3 := cancel3 x y
  have h4 := cancel4 x y
  have h5 := cancel5 x y
  have h6 := cancel6 x y
  rw [fourth] at h4
  simp only [diff,rate,r2,tail,err,Small.Piece.dir,R] at *
  linear_combination h3 + h4 + h5 + h6

theorem motion {x y : ℝ → ℝ} {a b t : ℝ} (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) :
    HasDerivAt (fun s => value (x s) (y s)) (diff (x t) (y t) a b) t := by
  have h₂ : HasDerivAt (fun s => R (x s) (y s)) (2*x t*a + 2*y t*b) t := by
    convert (hx.pow 2).add (hy.pow 2) using 1
    · rfl
    norm_num
  have h3 := (h₂.add ((hx.mul hy).const_mul v)).add (H3.motion hx hy)
  have h4 := h3.add (H4.motion hx hy)
  have h5 := h4.add (H5.motion hx hy)
  convert h5.add (H6.motion hx hy) using 1
  · rfl
  simp only [diff,tail,Small.Piece.dir]
  ring

theorem local_eval (z : Point) : near.field.eval z =
    (v*z.1 + z.2 + p z.1 z.2,-z.1 + q z.1 z.2) := by
  rw [Shape.eval]
  ext <;> simp only [Shape.P,Shape.Q,near,p,q] <;> ring

theorem along {γ : ℝ → Point} {t : ℝ} (hd : HasDerivAt γ (near.field.eval (γ t)) t) :
    HasDerivAt (E ∘ γ) (rate (γ t)) t := by
  rw [local_eval] at hd
  have hh := motion (vel_fst hd) (vel_snd hd)
  simp only [identity,Prod.mk.eta] at hh
  exact hh

theorem backwards {γ : ℝ → Point} {t : ℝ}
    (hd : HasDerivAt γ ((reverseField near.field).eval (γ t)) t) :
    HasDerivAt (E ∘ γ) (-rate (γ t)) t := by
  rw [reverse_eval,local_eval] at hd
  have hh := motion (vel_fst hd) (vel_snd hd)
  have he (x y a b : ℝ) : diff x y (-a) (-b) = -diff x y a b := by
    unfold diff tail Small.Piece.dir
    ring
  simp only [Prod.fst_neg,Prod.snd_neg,he,identity,Prod.mk.eta] at hh
  exact hh

end Energy

end Charts.Chen
end PositiveCycles
