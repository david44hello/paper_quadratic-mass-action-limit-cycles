/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local.Degree7
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A degree-seven potential for the logarithmic multiplier -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

def potential (x y : ℝ) :=
  D1.val x y +
    D2.val x y +
    D3.val x y +
    D4.val x y +
    D5.val x y +
    D6.val x y +
    D7.val x y

def variation (x y u v : ℝ) :=
  D1.dir x y u v +
    D2.dir x y u v +
    D3.dir x y u v +
    D4.dir x y u v +
    D5.dir x y u v +
    D6.dir x y u v +
    D7.dir x y u v

def correctionX (x y : ℝ) :=
  D1.dx x y +
    D2.dx x y +
    D3.dx x y +
    D4.dx x y +
    D5.dx x y +
    D6.dx x y +
    D7.dx x y

def rest (x y : ℝ) := D7.dir x y (P x y) (Q x y) - ε*x*correctionX x y

def average (u : ℝ) := -ε + J2*u + J4*u^2 + J6*u^3

theorem potential_motion {x y : ℝ → ℝ} {u v t : ℝ} (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => potential (x s) (y s)) (variation (x t) (y t) u v) t := by
  have h1 := D1.motion hx hy
  have h2 := h1.add (D2.motion hx hy)
  have h3 := h2.add (D3.motion hx hy)
  have h4 := h3.add (D4.motion hx hy)
  have h5 := h4.add (D5.motion hx hy)
  have h6 := h5.add (D6.motion hx hy)
  have h7 := h6.add (D7.motion hx hy)
  exact h7

theorem trace_identity (x y : ℝ) :
    song.field.trace (x,y) + variation x y (-y+P x y-ε*x) (x+Q x y) =
      average (R x y) + rest x y := by
  have h1 := cancel1 x y
  have h2 := cancel2 x y
  have h3 := cancel3 x y
  have h4 := cancel4 x y
  have h5 := cancel5 x y
  have h6 := cancel6 x y
  have h7 := cancel7 x y
  rw [variation,average,rest,correctionX]
  unfold Piece.dir R at *
  linear_combination h1 + h2 + h3 + h4 + h5 + h6 + h7

def corrected (z : Point) := average (ρ z) + rest z.1 z.2

theorem potential_along {γ : ℝ → Point} {t : ℝ}
    (hd : HasDerivAt γ (song.field.eval (γ t)) t) :
    HasDerivAt (fun s => potential (γ s).1 (γ s).2)
      (corrected (γ t) - song.field.trace (γ t)) t := by
  have he := potential_motion (Examples.vel_fst hd) (Examples.vel_snd hd)
  have hf := Small.field (γ t).1 (γ t).2
  rw [Prod.mk.eta] at hf
  simp only [hf] at he
  have hu := trace_identity (γ t).1 (γ t).2
  rw [Prod.mk.eta] at hu
  rw [corrected,ρ,← hu,add_sub_cancel_left]
  exact he

end Charts.Local
end PositiveCycles
