/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Balance.Roots
public import PositiveCycles.Balance.Changes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The endpoint levels at zero and infinity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Balance

open Cherkas Four

def atZero (f : Field) := (1+2*f.Q.yy)^2 / (f.Q.yy*(1+f.Q.yy))
def atInfinity (f : Field) := f.Q.xy^2 / ((1-f.Q.yy)*(-f.Q.xx))

def OccupiedSides (f : Field) : Prop :=
  ∀ c : ℝ, Four.BothSigns (level f c) (Iio 0) ∧ Four.BothSigns (level f c) (Ioi 0)

variable {f : Field} {p q : Point}

theorem occupied (hf : Regular f p q) (hp : Nested f p.1) (hq : Nested f q.1) :
    OccupiedSides f := by
  obtain ⟨_,_,_,_,_,_,_,_,o,_⟩ := hp
  obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := hq
  intro c
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := changes hf (Or.inl rfl) o c
  obtain ⟨⟨z,hz,hz'⟩,w,hw,hw'⟩ := changes hf (Or.inr rfl) r c
  have hl := hf.1.ordered.1.le
  have hr := hf.1.ordered.2.le
  exact ⟨⟨⟨x,neg_of_mul_pos_right hx hl,hx'⟩,y,neg_of_mul_pos_right hy hl,hy'⟩,
    ⟨z,pos_of_mul_pos_right hz hr,hz'⟩,w,pos_of_mul_pos_right hw hr,hw'⟩

theorem leading (hf : Regular f p q) :
    -f.Q.xy*(f.Q.xy/(f.Q.yy-1)) = (-f.Q.xx)*atInfinity f := by
  have h₁ := sub_ne_zero.mpr hf.1.power.2.ne
  have h₂ := sub_ne_zero.mpr hf.1.power.2.ne'
  have h₃ := hf.1.leading.ne
  unfold atInfinity
  field_simp
  ring

theorem low (hf : Regular f p q) :
    (1+2*f.Q.yy)/f.Q.yy + (1+2*f.Q.yy)/(1+f.Q.yy) = atZero f ∧
    (1+2*f.Q.yy)*((1+2*f.Q.yy)/(1+f.Q.yy)) = f.Q.yy*atZero f := by
  have h₁ := hf.1.power.1
  have h₂ := add_pos zero_lt_one h₁
  unfold atZero
  constructor <;> field_simp
  ring

theorem expansion (hf : Regular f p q) (c : ℝ) :
    ∃ b d : ℝ, level f c = quartic ((-f.Q.xx)*(atInfinity f-c)) b d
      (f.Q.y*(atZero f-c)) (f.Q.yy*(c-atZero f)) := by
  let A := f.Q.xy/(f.Q.yy-1)
  let B := f.Q.y/f.Q.yy
  let C := (1+2*f.Q.yy)/(1+f.Q.yy)
  refine ⟨-f.Q.xy*B-f.Q.y*A+c*f.Q.x,
    (1+2*f.Q.yy)*A-f.Q.y*B+f.Q.xy*C+c*(f.Q.c-f.Q.xy),?_⟩
  funext x
  have h₁ := leading hf
  obtain ⟨h₂,h₃⟩ := low hf
  unfold level W2 W4 R quartic A B C
  linear_combination x^4*h₁ + f.Q.y*x*h₂ - h₃

end Balance
end PositiveCycles
