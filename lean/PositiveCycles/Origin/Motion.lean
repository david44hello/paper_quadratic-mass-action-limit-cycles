/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Derivative of the test polynomial and positivity on the negative vertical ray -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

def testPoly (X Y : ℝ) :=
  F0.val X Y +
  F1.val X Y +
  F2.val X Y +
  F3.val X Y +
  F4.val X Y +
  F5.val X Y +
  F6.val X Y +
  F7.val X Y +
  F8.val X Y +
  F9.val X Y

def travel (X Y u v : ℝ) :=
  F0.dir X Y u v +
  F1.dir X Y u v +
  F2.dir X Y u v +
  F3.dir X Y u v +
  F4.dir X Y u v +
  F5.dir X Y u v +
  F6.dir X Y u v +
  F7.dir X Y u v +
  F8.dir X Y u v +
  F9.dir X Y u v

theorem travel_deriv {x y : ℝ → ℝ} {u v t : ℝ} (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => testPoly (x s) (y s)) (travel (x t) (y t) u v) t := by
  have h0 := F0.motion hx hy
  have h1 := h0.add (F1.motion hx hy)
  have h2 := h1.add (F2.motion hx hy)
  have h3 := h2.add (F3.motion hx hy)
  have h4 := h3.add (F4.motion hx hy)
  have h5 := h4.add (F5.motion hx hy)
  have h6 := h5.add (F6.motion hx hy)
  have h7 := h6.add (F7.motion hx hy)
  have h8 := h7.add (F8.motion hx hy)
  exact h8.add (F9.motion hx hy)

set_option maxHeartbeats 2500000 in
theorem ray_pos {Y : ℝ} (hy : Y < 0) : 0 < testPoly 0 Y := by
  suffices hp : 0 < testPoly 0 (-(-Y)) by rwa [neg_neg] at hp
  have h : 0 < -Y := neg_pos.mpr hy
  generalize -Y = v at h ⊢
  simp only [testPoly,F0,F1,F2,F3,F4,F5,F6,F7,F8,F9,Piece.plus,Piece.term]
  ring_nf
  positivity

def witness (z : Point) := testPoly (25*z.1) (25*z.2)

def velocity (z : Point) :=
  travel (25*z.1) (25*z.2) (25*(song.field.eval z).1) (25*(song.field.eval z).2)

theorem witness_deriv (γ : ℝ → Point) (t : ℝ) (hd : HasDerivAt γ (song.field.eval (γ t)) t) :
    HasDerivAt (witness ∘ γ) (velocity (γ t)) t :=
  travel_deriv ((Examples.vel_fst hd).const_mul 25) ((Examples.vel_snd hd).const_mul 25)

theorem witness_positive (y : ℝ) (hy : y < 0) : 0 < witness (0,y) := by
  change 0 < testPoly (25*0) (25*y)
  rw [mul_zero]
  exact ray_pos (mul_neg_of_pos_of_neg (by norm_num) hy)

def gap (X Y : ℝ) :=
  testPoly X Y*(song.lam + tilt X Y) -
    (1/2)*travel X Y (song.lam*X-Y+P X Y/25) (X+Q X Y/25)

theorem gap_scaled (z : Point) :
    witness z * song.field.trace z - (1/2)*velocity z = gap (25*z.1) (25*z.2) := by
  have ht : song.field.trace z = song.lam + tilt (25*z.1) (25*z.2) := by
    simp only [Data.field,Field.trace,Quad.dx,Quad.dy,tilt,song]
    ring
  have hu : 25*(song.field.eval z).1 =
      song.lam*(25*z.1)-25*z.2+P (25*z.1) (25*z.2)/25 := by
    rw [Far.field]
    simp only [Far.P,P]
    ring
  have hv : 25*(song.field.eval z).2 = 25*z.1+Q (25*z.1) (25*z.2)/25 := by
    rw [Far.field]
    simp only [Far.Q,Q]
    ring
  rw [witness,velocity,gap,ht,hu,hv]

end Charts.Origin
end PositiveCycles
