/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Charts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Four straight barriers in the half-plane of the second focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

def R : ℝ := 10^18
def C : ℝ := 10^7

def P (x y : ℝ) := song.lam*x - y - 10*x^2 + song.c*x*y + y^2
def Q (x y : ℝ) := x * (1+x-song.M*y)

theorem field (z : Point) : song.field.eval z = (P z.1 z.2,Q z.1 z.2) := by
  simp only [P,Q,song,Data.field,Field.eval,Quad.eval]
  congr 1 <;> ring

theorem bounds :
    -1 < song.lam ∧ song.lam < 0 ∧ 4 < song.c ∧ song.c < 5 ∧ 249/10 < song.M ∧ song.M < 26 := by
  norm_num [song]

variable {x y : ℝ}

/-- This line also bounds the height of the lower section hit from below. -/
theorem tilt (x : ℝ) : 0 < Q x (1/24 + x/30) - P x (1/24 + x/30) / 30 := by
  let a := 1 - song.M/30 + (10 - song.c/30 - 1/30^2)/30
  let b := 1 - song.M/24 - (song.lam - 1/30 + song.c/24 + 2/(24*30))/30
  have he : Q x (1/24 + x/30) - P x (1/24 + x/30) / 30 =
      a*x^2 + b*x + 23/(24^2*30) := by unfold Q P a b; ring
  rw [he]
  have ha : 0 < a := by norm_num [a,song]
  have hd : b^2 < 4*a*(23/(24^2*30)) := by norm_num [a,b,song]
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*a by positivity)
  linarith only [sq_nonneg (2*a*x+b),hd]

theorem floor (hx : 1/24 + x/30 ≤ 1/30) : 0 < Q x (1/30) := by
  have h : x ≤ -1/4 := by linarith
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith [bounds.2.2.2.2.1])

theorem east (hy : 0 < y) (hu : y ≤ R) : P R y < 0 := by
  have hr : 0 < R := by norm_num [R]
  have hc := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right bounds.2.2.2.1 hr) hy
  unfold P
  nlinarith only [hc,hy,mul_neg_of_neg_of_pos bounds.2.1 hr,
    mul_le_mul_of_nonneg_left hu hr.le,mul_le_mul_of_nonneg_right hu hy.le,sq_pos_of_pos hr]

theorem roof (hy : 3 ≤ y) (h₁ : -(y/100) ≤ x) (h₂ : x ≤ y) : 0 < P x y - 2*Q x y := by
  obtain ⟨hl,hu,hc,hd,hm,hn⟩ := bounds
  have hp : 0 < y := by linarith
  have hpos : 0 < y*(y-1) := by exact mul_pos hp (by linarith)
  unfold P Q
  rcases le_total 0 x with hx|hx
  · have hh : 0 < (song.c + 2*song.M)*y - 12*x + song.lam - 2 := by
      nlinarith only [mul_lt_mul_of_pos_right hc hp,mul_lt_mul_of_pos_right hm hp,hy,h₂,hl]
    linarith only [hpos,mul_nonneg hx hh.le]
  · have h₃ : 0 < y * (y*42/100 - 1) := mul_pos hp (by linarith)
    have ha := mul_le_mul_of_nonneg_right h₁ hp.le
    have hb := mul_le_mul_of_nonpos_right (show song.c + 2*song.M ≤ 57 by linarith)
      (mul_nonpos_of_nonpos_of_nonneg hx hp.le)
    linarith only [ha,hb,h₃,mul_nonneg_of_nonpos_of_nonpos
      (show song.lam - 2 ≤ 0 by linarith) hx,
      mul_le_mul_of_nonpos_right h₁ hx,mul_nonneg (sub_nonneg.mpr h₁) hp.le,sq_pos_of_pos hp]

end Charts.Far
end PositiveCycles
