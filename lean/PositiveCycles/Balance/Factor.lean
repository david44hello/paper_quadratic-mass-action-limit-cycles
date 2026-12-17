/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Balance.Level
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Real quartics with four marked roots -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Balance

def quartic (a b c d e x : ℝ) := a*x^4 + b*x^3 + c*x^2 + d*x + e

variable {a b c d e i j k l : ℝ}

/-- Successive differences remove the four roots without any division
by a leading coefficient. -/
theorem factor (h₁ : i < j) (h₂ : j < k) (h₃ : k < l)
    (hi : quartic a b c d e i = 0) (hj : quartic a b c d e j = 0)
    (hk : quartic a b c d e k = 0) (hl : quartic a b c d e l = 0) (x : ℝ) :
    quartic a b c d e x = a*(x-i)*(x-j)*(x-k)*(x-l) := by
  let B := b+a*i
  let C := c+B*i
  let D := d+C*i
  let f := fun y => a*y^3+B*y^2+C*y+D
  let g := fun y => a*y^2+(B+a*j)*y+(C+(B+a*j)*j)
  let p := fun y => a*y+(B+a*j+a*k)
  have h (y) : quartic a b c d e y = (y-i)*f y := by
    unfold f D C B
    unfold quartic at hi ⊢
    linear_combination hi
  have h' (y) : f y = (y-j)*g y := by
    rw [h] at hj
    have he := (mul_eq_zero.mp hj).resolve_left (sub_ne_zero.mpr h₁.ne')
    unfold f at he ⊢
    unfold g
    linear_combination he
  have h'' (y) : g y = (y-k)*p y := by
    rw [h,h'] at hk
    have he := (mul_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left
      (sub_ne_zero.mpr (h₁.trans h₂).ne'))).resolve_left (sub_ne_zero.mpr h₂.ne')
    unfold g at he ⊢
    unfold p
    linear_combination he
  rw [h,h',h''] at hl ⊢
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left
    (sub_ne_zero.mpr (h₁.trans (h₂.trans h₃)).ne'))).resolve_left
      (sub_ne_zero.mpr (h₂.trans h₃).ne'))).resolve_left (sub_ne_zero.mpr h₃.ne')
  have hp : p x = a*(x-l) := by
    unfold p at he ⊢
    linear_combination he
  rw [hp]
  ring

end Balance
end PositiveCycles
