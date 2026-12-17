/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Characteristic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Weighted flux on a vertical segment followed by a horizontal segment -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

namespace Arc

variable {L : Side} (f g : Arc L) {t s d e v : ℝ} {a b : ℝ → ℝ}

/-- Flux from (x,z) to (x,w), then from (x,w) to (y,w). -/
def chord (t s : ℝ) :=
  (L.A (f.x t) - 1) * (Z f.c (g.z s) - Z f.c (f.z t)) -
    (W f.c (g.z s) - W f.c (f.z t)) - V f.c (g.z s) * (L.G (g.x s) - L.G (f.x t))

def P (t s : ℝ) := L.σ * exp (f.H t) * f.chord g t s

def first (t s : ℝ) := L.σ * exp (f.H t) * (f.r t * f.Q t) *
  (J f.c (f.z t) (g.z s) + V f.c (g.z s) * (L.G (g.x s) - L.G (f.x t)))

def second (t s : ℝ) := L.σ * exp (f.H t) * (g.r s * L.B (g.x s)) *
  V f.c (g.z s) * (L.R f.c (f.x t) - L.R f.c (g.x s))

theorem chord_deriv (ha : HasDerivAt a d v) (hb : HasDerivAt b e v)
    (ht : a v ∈ Icc f.a f.b) (hs : b v ∈ Icc g.a g.b) :
    HasDerivAt (fun u => f.chord g (a u) (b u))
      (f.r (a v) * f.Q (a v) * (L.A (f.x (a v)) - exp (f.z (a v))) *
        (Z f.c (g.z (b v)) - Z f.c (f.z (a v))) * d +
       g.r (b v) * L.B (g.x (b v)) * V f.c (g.z (b v)) *
        (L.R f.c (f.x (a v)) - L.R f.c (g.x (b v))) * e) v := by
  have hx := (f.dx _).comp v ha
  have hz := (f.dz _).comp v ha
  have hy := (g.dx _).comp v hb
  have hw := (g.dz _).comp v hb
  have hA := (L.dA (f.inside ht)).comp v hx
  have hZ := ((dZ f.c _).comp v hw).sub ((dZ f.c _).comp v hz)
  have hW := ((dW f.c _).comp v hw).sub ((dW f.c _).comp v hz)
  have hG := ((L.dG (g.inside hs)).comp v hy).sub ((L.dG (f.inside ht)).comp v hx)
  have hV := (dV f.c _).comp v hw
  convert! ((((hA.sub_const 1).mul hZ).sub hW).sub (hV.mul hG)) using 1
  simp only [Pi.sub_apply,Function.comp_apply,Q,Side.q,Side.R]
  have he := V_sub f.c (f.z (a v)) (g.z (b v))
  rw [show V f.c (g.z (b v)) = _ from (sub_eq_iff_eq_add.mp he)]
  ring

theorem P_deriv (ha : HasDerivAt a d v) (hb : HasDerivAt b e v)
    (ht : a v ∈ Icc f.a f.b) (hs : b v ∈ Icc g.a g.b) :
    HasDerivAt (fun u => f.P g (a u) (b u))
      (f.first g (a v) (b v) * d + f.second g (a v) (b v) * e) v := by
  convert! ((((f.dH ht).comp v ha).exp).const_mul L.σ).mul (f.chord_deriv g ha hb ht hs) using 1
  simp only [Function.comp_apply,first,second,J,chord]
  ring

theorem P_path (hb : HasDerivAt b e t)
    (ht : t ∈ Icc f.a f.b) (hs : b t ∈ Icc g.a g.b) :
    HasDerivAt (fun u => f.P g u (b u))
      (f.first g t (b t) + f.second g t (b t) * e) t := by
  simpa only [mul_one] using! f.P_deriv g (hasDerivAt_id' t) hb ht hs

theorem P_fixed (ht : t ∈ Icc f.a f.b) (hs : s ∈ Icc g.a g.b) :
    HasDerivAt (f.P g t) (f.second g t s) s := by
  simpa only [mul_one,mul_zero,zero_add] using!
    f.P_deriv g (hasDerivAt_const s t) (hasDerivAt_id' s) ht hs

theorem P_cont {U : Set ℝ} (hb : ContinuousOn b U) (ha : U ⊆ Icc f.a f.b)
    (hs : MapsTo b U (Icc g.a g.b)) : ContinuousOn (fun u => f.P g u (b u)) U := by
  intro t ht
  have hx := f.inside (ha ht)
  have hy := g.inside (hs ht)
  have hy' := g.cx.continuousAt.comp_continuousWithinAt (hb t ht)
  have hw := g.cz.continuousAt.comp_continuousWithinAt (hb t ht)
  have hz := f.cz.continuousAt (x := t)
  have hA := (L.dA hx).continuousAt.comp (f.cx.continuousAt (x := t))
  have hH := (f.dH (ha ht)).exp.continuousAt
  have hZ := ((dZ f.c _).continuousAt.comp_continuousWithinAt hw).sub
    (((dZ f.c _).continuousAt.comp hz).continuousWithinAt)
  have hW := ((dW f.c _).continuousAt.comp_continuousWithinAt hw).sub
    (((dW f.c _).continuousAt.comp hz).continuousWithinAt)
  have hG := ((show ContinuousAt L.G ((g.x ∘ b) t) from (L.dG hy).continuousAt).comp_continuousWithinAt hy').sub
    (((L.dG hx).continuousAt.comp f.cx.continuousAt).continuousWithinAt)
  have hV := (dV f.c _).continuousAt.comp_continuousWithinAt hw
  exact (continuousWithinAt_const.mul hH.continuousWithinAt).mul
    (((hA.continuousWithinAt.sub continuousWithinAt_const).mul hZ).sub hW |>.sub (hV.mul hG))

@[simp] theorem P_self (t : ℝ) : f.P f t t = 0 := by simp [P,chord]

end Arc

end Lienard
end PositiveCycles
