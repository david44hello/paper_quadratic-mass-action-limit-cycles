/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.Walls
public import PositiveCycles.Examples.Multiplier
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An angular barrier for the second focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

open Examples

def energy (x v : ℝ) := (song.M-1)*x^2 + (song.c+song.lam)*x*v + v^2
def angle (x y : ℝ) := (y-1)*P x y - x*Q x y

def trace := song.c + song.lam

theorem trace_bounds : 3 < trace ∧ trace < 5 := by
  unfold trace
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := bounds
  constructor <;> linarith

theorem lower (x v : ℝ) : (x^2+v^2)/2 ≤ energy x v := by
  have ht : trace*x*v + (25*x^2 + v^2)/2 ≥ 0 := by
    rcases le_total 0 (x*v) with h|h
    · nlinarith [mul_nonneg (show 0 ≤ trace by linarith [trace_bounds]) h]
    · linarith [mul_le_mul_of_nonpos_right trace_bounds.2.le h,sq_nonneg (5*x+v)]
  change _ ≤ (song.M-1)*x^2 + trace*x*v + v^2
  linarith only [ht,mul_le_mul_of_nonneg_right bounds.2.2.2.2.1.le (sq_nonneg x),sq_nonneg x]

def ax (x y : ℝ) := (y-1)*(song.lam-20*x+song.c*y) - Q x y - x*(1+2*x-song.M*y)
def ay (x y : ℝ) := P x y + (y-1)*(-1+song.c*x+2*y) + song.M*x^2
def motion (x y : ℝ) := ax x y * P x y + ay x y * Q x y

theorem angle_deriv {γ : ℝ → Point}
    (hd : HasDerivAt γ (song.field.eval (γ 0)) 0) :
    HasDerivAt (fun t => angle (γ t).1 (γ t).2) (motion (γ 0).1 (γ 0).2) 0 := by
  rw [field] at hd
  have hx := vel_fst hd
  have hy := vel_snd hd
  have hp := ((((hx.const_mul song.lam).sub hy).sub ((hx.pow 2).const_mul 10)).add
    ((hx.const_mul song.c).mul hy)).add (hy.pow 2)
  have hq := hx.mul ((hx.const_add 1).sub (hy.const_mul song.M))
  convert! ((hy.sub_const 1).mul hp).sub (hx.mul hq) using 1
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,motion,ax,ay,P,Q]
  norm_num
  ring

variable {x y : ℝ}

theorem turn_positive (hy : 1/30 ≤ y) (he : 0 < energy x (y-1))
    (hx : x ≤ 7*y) : 0 < angle x y := by
  have hp : 0 < y := by linarith
  have hu : 0 < song.c*y + song.lam := by
    have ht : -(1/100) < song.lam := by norm_num [song]
    linarith [mul_lt_mul_of_pos_right bounds.2.2.1 hp]
  have hl : song.c*y + song.lam < 5*y := by
    linarith [mul_lt_mul_of_pos_right bounds.2.2.2.1 hp,bounds.2.1]
  have hw : 0 ≤ 25/4*x^2*y + (song.c*y + song.lam)*x*(y-1) + y*(y-1)^2 := by
    rcases le_total 0 (x*(y-1)) with h|h
    · linarith only [mul_nonneg hu.le h,mul_nonneg hp.le (sq_nonneg x),
        mul_nonneg hp.le (sq_nonneg (y-1))]
    · linarith only [mul_le_mul_of_nonpos_right hl.le h,
        mul_nonneg hp.le (sq_nonneg (5*x+2*(y-1)))]
  by_cases hn : x = 0
  · subst x
    simp only [energy,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] at he
    convert mul_pos hp he using 1
    unfold angle P Q
    ring
  have ha : 0 < (song.M-10-25/4)*y + 9-x := by
    linarith [mul_lt_mul_of_pos_right bounds.2.2.2.2.1 hp]
  unfold angle P Q
  linarith only [hw,mul_pos ha (sq_pos_of_ne_zero hn)]

theorem tangent (hy : 1/30 ≤ y) (he : 0 < energy x (y-1)) (ht : angle x y = 0) :
    0 < motion x y := by
  have hx : 7*y < x := lt_of_not_ge fun h => (turn_positive hy he h).ne' ht
  have hp : 0 < y := by linarith
  have hq : 0 < x := by linarith
  have hP : P x y < 0 := by
    unfold P
    linarith only [hp,mul_lt_mul_of_pos_right hx hp,mul_lt_mul_of_pos_right hx hq,
      mul_neg_of_neg_of_pos bounds.2.1 hq,
      mul_lt_mul_of_pos_right bounds.2.2.2.1 (mul_pos hq hp),sq_nonneg x]
  have hi : x * motion x y = P x y * (3 * angle x y - energy x (y-1)) -
      angle x y * ay x y := by
    unfold motion angle energy ax ay P Q
    ring
  rw [ht,mul_zero,zero_mul,sub_zero,zero_sub] at hi
  exact pos_of_mul_pos_right (hi.symm ▸ mul_pos_of_neg_of_neg hP (neg_neg_of_pos he)) hq.le

end Charts.Far
end PositiveCycles
