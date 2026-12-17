/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.ReactionCount
public import PositiveCycles.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Obstructions from missing quadratic coefficients -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

/-- Two distinct positive equilibria of equal, nonzero Jacobian sign. -/
def SameSign (G : Field) : Prop :=
  ∃ z w, Positive z ∧ Positive w ∧ z ≠ w ∧ Equilibrium G z ∧ Equilibrium G w ∧
    0 < G.det z * G.det w

def absent (G : Field) (f : Quad → ℝ) := f G.P = 0 ∧ f G.Q = 0

variable {G : Field} {z w : Point}

theorem SameSign.swap (h : SameSign G) : SameSign G.exchange := by
  obtain ⟨z,w,hz,hw,hne,he,hf,hd⟩ := h
  refine ⟨z.swap,w.swap,⟨hz.2,hz.1⟩,⟨hw.2,hw.1⟩,Prod.swap_injective.ne hne,?_,?_,?_⟩
  · rw [Equilibrium,Field.exchange_eval,Prod.swap_swap,show G.eval z = 0 from he]
    rfl
  · rw [Equilibrium,Field.exchange_eval,Prod.swap_swap,show G.eval w = 0 from hf]
    rfl
  · rwa [Field.exchange_det,Field.exchange_det,Prod.swap_swap,Prod.swap_swap]

def half (z w : Point) : Point := ((z.1+w.1)/2,(z.2+w.2)/2)

theorem half_slope (f : Quad) (z w : Point) :
    f.dx (half z w)*(z.1-w.1) + f.dy (half z w)*(z.2-w.2) = f.eval z - f.eval w := by
  simp only [Quad.dx,Quad.dy,Quad.eval,half]
  ring

theorem half_singular (hne : z ≠ w) (he : Equilibrium G z) (hf : Equilibrium G w) :
    G.det (half z w) = 0 := by
  have hp := half_slope G.P z w
  have hq := half_slope G.Q z w
  rw [show G.P.eval z = 0 from congrArg Prod.fst he,
    show G.P.eval w = 0 from congrArg Prod.fst hf,sub_zero] at hp
  rw [show G.Q.eval z = 0 from congrArg Prod.snd he,
    show G.Q.eval w = 0 from congrArg Prod.snd hf,sub_zero] at hq
  by_cases hx : z.1 = w.1
  · have hy : z.2 ≠ w.2 := fun h => hne (Prod.ext hx h)
    apply mul_right_cancel₀ (sub_ne_zero.mpr hy)
    rw [Field.det]
    linear_combination G.P.dx (half z w) * hq - G.Q.dx (half z w) * hp
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    rw [Field.det]
    linear_combination G.Q.dy (half z w) * hp - G.P.dy (half z w) * hq

theorem SameSign.not_affine (h : SameSign G)
    (ha : ∀ z w, G.det z + G.det w = 2*G.det (half z w)) : False := by
  obtain ⟨z,w,-,-,hne,he,hf,hd⟩ := h
  have hh := ha z w
  rw [half_singular hne he hf,mul_zero] at hh
  rw [eq_neg_of_add_eq_zero_left hh,neg_mul] at hd
  exact (mul_self_nonneg _).not_gt (neg_pos.mp hd)

theorem SameSign.no_squares (h : SameSign G) (h₁ : absent G Quad.xx) (h₂ : absent G Quad.yy) :
    False := by
  apply h.not_affine
  intro z w
  simp only [Field.det,Quad.dx,Quad.dy,half,h₁.1,h₁.2,h₂.1,h₂.2]
  ring

theorem SameSign.no_second (h : SameSign G) (h₁ : absent G Quad.xy) (h₂ : absent G Quad.yy) :
    False := by
  apply h.not_affine
  intro z w
  simp only [Field.det,Quad.dx,Quad.dy,half,h₁.1,h₁.2,h₂.1,h₂.2]
  ring

def useSquare (f : Quad) : Quad := ⟨f.c,f.x,f.yy,f.xx,0,0⟩

theorem square_eval (f : Quad) (hy : f.y = 0) (hm : f.xy = 0) (z : Point) :
    (useSquare f).eval (z.1,z.2^2) = f.eval z := by
  simp only [useSquare,Quad.eval,hy,hm]
  ring

theorem SameSign.no_linear_mixed (h : SameSign G) (h₁ : absent G Quad.y)
    (h₂ : absent G Quad.xy) : False := by
  let F : Field := ⟨useSquare G.P,useSquare G.Q⟩
  let u : Point → Point := fun z => (z.1,z.2^2)
  have hev (z : Point) : F.eval (u z) = G.eval z :=
    Prod.ext (square_eval _ h₁.1 h₂.1 z) (square_eval _ h₁.2 h₂.2 z)
  have hdet (z : Point) : G.det z = 2*z.2*F.det (u z) := by
    simp only [F,u,useSquare,Field.det,Quad.dx,Quad.dy,h₁.1,h₁.2,h₂.1,h₂.2]
    ring
  apply SameSign.no_second (G := F) _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  obtain ⟨z,w,hz,hw,hne,he,hf,hd⟩ := h
  refine ⟨u z,u w,⟨hz.1,pow_pos hz.2 _⟩,⟨hw.1,pow_pos hw.2 _⟩,?_,
    (hev z).trans he,(hev w).trans hf,?_⟩
  · intro hzw
    apply hne
    have hs : z.2^2 = w.2^2 := congrArg Prod.snd hzw
    have hx := congrArg Prod.fst hzw
    exact Prod.ext hx ((sq_eq_sq₀ hz.2.le hw.2.le).mp hs)
  · rw [hdet,hdet] at hd
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*z.2*w.2 from by have := hz.2; have := hw.2; positivity)
    convert hd using 1
    ring

end PositiveCycles.Examples
