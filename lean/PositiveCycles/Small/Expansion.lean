/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Degree9
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The degree-nine energy with a correction for the linear trace -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Examples

def energy (x y : ℝ) :=
  H2.val x y +
    H3.val x y +
    H4.val x y +
    H5.val x y +
    H6.val x y +
    H7.val x y +
    H8.val x y +
    H9.val x y + ε*(x*y)

def change (x y u v : ℝ) :=
  H2.dir x y u v +
    H3.dir x y u v +
    H4.dir x y u v +
    H5.dir x y u v +
    H6.dir x y u v +
    H7.dir x y u v +
    H8.dir x y u v +
    H9.dir x y u v + ε*(u*y+x*v)

def radial (s : ℝ) := -ε*s + K4*s^2 + K6*s^3 + K8*s^4

def tailX (x y : ℝ) :=
  H3.dx x y +
    H4.dx x y +
    H5.dx x y +
    H6.dx x y +
    H7.dx x y +
    H8.dx x y +
    H9.dx x y

def error (x y : ℝ) :=
  H9.dir x y (P x y) (Q x y) +
  ε*(P x y*y+x*Q x y-ε*x*y-x*tailX x y)

theorem energy_motion {x y : ℝ → ℝ} {u v t : ℝ} (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => energy (x s) (y s)) (change (x t) (y t) u v) t := by
  have h₂ := H2.motion hx hy
  have h3 := h₂.add (H3.motion hx hy)
  have h4 := h3.add (H4.motion hx hy)
  have h5 := h4.add (H5.motion hx hy)
  have h6 := h5.add (H6.motion hx hy)
  have h7 := h6.add (H7.motion hx hy)
  have h8 := h7.add (H8.motion hx hy)
  have h9 := h8.add (H9.motion hx hy)
  exact h9.add ((hx.mul hy).const_mul ε)

theorem rate_identity (x y : ℝ) :
    change x y (-y+P x y-ε*x) (x+Q x y) = radial (R x y) + error x y := by
  have h3 := rotate3 x y
  have h4 := rotate4 x y
  have h5 := rotate5 x y
  have h6 := rotate6 x y
  have h7 := rotate7 x y
  have h8 := rotate8 x y
  have h9 := rotate9 x y
  rw [quadratic] at h3
  rw [change,quadratic,radial,error,tailX]
  unfold Piece.dir R at *
  linear_combination h3 + h4 + h5 + h6 + h7 + h8 + h9

def E (z : Point) := energy z.1 z.2
def ρ (z : Point) := R z.1 z.2
def rate (z : Point) := radial (ρ z) + error z.1 z.2

theorem along {γ : ℝ → Point} {t : ℝ} (hd : HasDerivAt γ (song.field.eval (γ t)) t) :
    HasDerivAt (E ∘ γ) (rate (γ t)) t := by
  have he := energy_motion (vel_fst hd) (vel_snd hd)
  have hf := field (γ t).1 (γ t).2
  rw [Prod.mk.eta] at hf
  simp only [hf,rate_identity] at he
  exact he

end Charts.Small
end PositiveCycles
