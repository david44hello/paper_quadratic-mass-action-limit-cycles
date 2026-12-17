/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Criterion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A quartic polynomial and the homogeneous form of its derivative test -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

def quartic (X v w : ℝ) :=
  (7050*v^2 + 6764*X*v + 6275*X^2)*w^2 +
  (10000*v^3 + 9590*X*v^2 + 8291*X^2*v - 196*X^3)*w +
  (2794*v^4 + 2746*X*v^3 + 2550*X^2*v^2 + 462*X^3*v + 2168*X^4)

def dx (X v w : ℝ) :=
  (6764*v + 12550*X)*w^2 + (9590*v^2 + 16582*X*v - 588*X^2)*w +
  (2746*v^3 + 5100*X*v^2 + 1386*X^2*v + 8672*X^3)

def dv (X v w : ℝ) :=
  (14100*v + 6764*X)*w^2 + (30000*v^2 + 19180*X*v + 8291*X^2)*w +
  (11176*v^3 + 8238*X*v^2 + 5100*X^2*v + 462*X^3)

def velocity (X v w : ℝ) :=
  ((song.lam+song.c)*X + 5*v)*w - 2*X^2 + song.c*X*v + 5*v^2

def vertical (X v w : ℝ) :=
  (1-song.M)*X*w/5 + X^2/25 - song.M*X*v/5

def div (X v w : ℝ) :=
  (song.lam+song.c)*w - (20+song.M)*X/5 + song.c*v

def gap (X v w : ℝ) := dx X v w * velocity X v w + dv X v w * vertical X v w -
  22/25 * div X v w * quartic X v w

def H (p : Point) := quartic (5*p.1) (p.2-1) 1

theorem H_pos (u : ℝ) (hu : u ∈ Ioo (1/24:ℝ) 1) : 0 < H (ray u) := by
  have he : H (ray u) = (u-1)^2 * (2794*u^2 + 4412*u - 156) := by
    simp only [H,ray,quartic]
    ring
  rw [he]
  exact mul_pos (sq_pos_of_ne_zero (sub_neg.mpr hu.2).ne)
    (by linarith [sq_nonneg u,hu.1])

theorem quartic_deriv {X v : ℝ → ℝ} {t a b : ℝ}
    (hx : HasDerivAt X a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => quartic (X s) (v s) 1)
      (dx (X t) (v t) 1*a + dv (X t) (v t) 1*b) t := by
  have h₂ := ((((hv.pow 2).const_mul 7050).add ((hx.const_mul 6764).mul hv)).add
    ((hx.pow 2).const_mul 6275)).mul_const ((1:ℝ)^2)
  have h₃ := (((((hv.pow 3).const_mul 10000).add ((hx.const_mul 9590).mul (hv.pow 2))).add
    (((hx.pow 2).const_mul 8291).mul hv)).sub ((hx.pow 3).const_mul 196)).mul_const 1
  have h₄ := (((((hv.pow 4).const_mul 2794).add ((hx.const_mul 2746).mul (hv.pow 3))).add
    (((hx.pow 2).const_mul 2550).mul (hv.pow 2))).add
    (((hx.pow 3).const_mul 462).mul hv)).add ((hx.pow 4).const_mul 2168)
  convert! (h₂.add h₃).add h₄ using 1
  simp only [Pi.pow_apply,dx,dv]
  norm_num
  ring

theorem H_cert (h : ∀ p, area p → 0 < gap (5*p.1) (p.2-1) 1) : Certificate H := by
  refine ⟨H_pos,?_⟩
  intro γ t ha hd
  have hx := (Examples.vel_fst hd).const_mul 5
  have hv := (Examples.vel_snd hd).sub_const 1
  refine ⟨_,quartic_deriv hx hv,?_⟩
  have he := h _ ha
  rw [gap,sub_pos] at he
  have hp (p : Point) : velocity (5*p.1) (p.2-1) 1 = 5*(song.field.eval p).1 := by
    rw [Far.field]
    simp only [velocity,Far.P]
    ring
  have hq (p : Point) : vertical (5*p.1) (p.2-1) 1 = (song.field.eval p).2 := by
    rw [Far.field]
    simp only [vertical,Far.Q]
    ring
  have ht (p : Point) : div (5*p.1) (p.2-1) 1 = song.field.trace p := by
    simp only [div,Field.trace,Data.field,Quad.dx,Quad.dy, show song.A = 10 from rfl]
    ring
  rw [hp,hq,ht] at he
  exact he

end Charts.Outer
end PositiveCycles
