/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Sparse
public import PositiveCycles.Examples.Cubic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Eliminating the first coordinate in the exceptional support -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

variable {G : Field} {z w : Point}

def minor₀ (G : Field) := G.P.c*G.Q.x-G.Q.c*G.P.x
def minor₁ (G : Field) := G.Q.c*G.P.xy-G.P.c*G.Q.xy
def minor₂ (G : Field) := G.P.yy*G.Q.x-G.Q.yy*G.P.x
def minor₃ (G : Field) := G.Q.yy*G.P.xy-G.P.yy*G.Q.xy

theorem eliminate (h₁ : absent G Quad.xx) (h₂ : absent G Quad.y)
    (he : Equilibrium G z) (hd : 0 < G.det z) :
    Falling (minor₀ G) (minor₁ G) (minor₂ G) (minor₃ G) z.2 := by
  have hp : G.P.eval z = 0 := congrArg Prod.fst he
  have hq : G.Q.eval z = 0 := congrArg Prod.snd he
  simp only [Quad.eval,h₁.1,h₁.2,h₂.1,h₂.2] at hp hq
  constructor
  · unfold minor₀ minor₁ minor₂ minor₃
    linear_combination (G.Q.x+G.Q.xy*z.2)*hp - (G.P.x+G.P.xy*z.2)*hq
  · have hh : -(minor₁ G)+2*minor₂ G*z.2-3*minor₃ G*z.2^2 = -G.det z := by
      simp only [minor₁,minor₂,minor₃,Field.det,Quad.dx,Quad.dy,h₁.1,h₁.2,h₂.1,h₂.2]
      linear_combination G.Q.xy*hp - G.P.xy*hq
    exact hh.trans_lt (neg_neg_of_pos hd)

theorem vertical_distinct (h₁ : absent G Quad.xx) (hne : z ≠ w)
    (he : Equilibrium G z) (hf : Equilibrium G w) (hd : 0 < G.det z) : z.2 ≠ w.2 := by
  intro hy
  have hx : z.1-w.1 ≠ 0 := sub_ne_zero.mpr fun heq => hne (Prod.ext heq hy)
  have zero (f : Quad) (ha : f.xx = 0) (hp : f.eval z = 0) (hq : f.eval w = 0) :
      f.dx z = 0 := by
    have hs := half_slope f z w
    rw [hp,hq,hy,sub_self,mul_zero,add_zero,sub_zero] at hs
    have hh : f.dx z = f.dx (half z w) := by
      simp only [Quad.dx,half,ha,hy]
      ring
    exact hh.trans ((mul_eq_zero.mp hs).resolve_right hx)
  have hP := zero G.P h₁.1 (congrArg Prod.fst he) (congrArg Prod.fst hf)
  have hQ := zero G.Q h₁.2 (congrArg Prod.snd he) (congrArg Prod.snd hf)
  simp [Field.det,hP,hQ] at hd

theorem focus_det_pos (h : Focus G z) : 0 < G.det z := by
  linarith [h.2,sq_nonneg (G.trace z)]

theorem no_mixed (h : Kinetic G) (hz : Positive z) (hf : Focus G z)
    (h₀ : absent G Quad.xy) : False := by
  obtain ⟨-,hy,hyy,-,hx,hxx⟩ := h
  have hxz := hz.1
  have hyz := hz.2
  have hp : 0 ≤ G.P.dy z := by rw [Quad.dy,h₀.1]; positivity
  have hq : 0 ≤ G.Q.dx z := by rw [Quad.dx,h₀.2]; positivity
  have hd := hf.2
  rw [Field.trace,Field.det] at hd
  linarith [mul_nonneg hp hq,sq_nonneg (G.P.dx z-G.Q.dy z)]

end PositiveCycles.Examples
