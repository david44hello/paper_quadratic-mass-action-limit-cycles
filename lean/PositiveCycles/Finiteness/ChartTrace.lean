/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.DirectionExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Trace invariance in the selected basis -/

@[expose] public section
noncomputable section
namespace PositiveCycles.ExactFrame
open Set Filter Topology Charts Four Plane

variable {f : Field} {p q : Point} {m : Form} {u : ℝ}

namespace Raw
variable (s : Raw m u)

theorem mapped (z v : Point) (t : ℝ) :
    s.system.eval (s.map z+t • s.L v) = s.L (m.field.eval (z+t • v)) := by
  have he : s.map z + t • s.L v = s.map (z+t • v) := by
    change (origin m u + s.L z) + t • s.L v = origin m u + s.L (z+t • v)
    rw [map_add,map_smul,add_assoc]
  rw [he,s.eval_eq]

theorem along_left (z v : Point) :
    scaleX m u * s.system.P.slope (s.map z) (s.L v) =
      m.field.Q.slope z v - u*m.field.P.slope z v := by
  have he (t : ℝ) :
      scaleX m u * s.system.P.eval (s.map z+t • s.L v) =
        m.field.Q.eval (z+t • v) - u*m.field.P.eval (z+t • v) := by
    have hh := congrArg Prod.fst (s.mapped z v t)
    change s.system.P.eval (s.map z+t • s.L v) =
      (m.field.Q.eval (z+t • v)-u*m.field.P.eval (z+t • v))/scaleX m u at hh
    rw [hh,mul_div_cancel₀ _ s.scale_ne]
  simp only [Quad.along] at he
  linear_combination (he 1 - he (-1))/2

theorem along_right (z v : Point) :
    s.system.Q.slope (s.map z) (s.L v) =
      K m u*m.field.P.slope z v + R m u*(m.field.Q.slope z v - u*m.field.P.slope z v) := by
  have he (t : ℝ) :
      s.system.Q.eval (s.map z+t • s.L v) =
        K m u*m.field.P.eval (z+t • v) +
          R m u*(m.field.Q.eval (z+t • v) - u*m.field.P.eval (z+t • v)) :=
    congrArg Prod.snd (s.mapped z v t)
  simp only [Quad.along] at he
  linear_combination (he 1 - he (-1))/2

theorem trace (z : Point) : s.system.trace (s.map z) = m.field.trace z := by
  have h₁ := s.along_left z (1,u)
  have h₂ := s.along_left z (0,scaleX m u)
  have h₃ := s.along_right z (1,u)
  have he : s.L (1,u) = (0,K m u) := by ext <;> simp [L,basis]
  have hh : s.L (0,scaleX m u) = (1,R m u*scaleX m u) := by
    ext <;> simp [L,basis,s.scale_ne]
  rw [he] at h₁ h₃
  rw [hh] at h₂
  simp only [Quad.slope] at h₁ h₂ h₃
  unfold Field.trace
  apply mul_left_cancel₀ (mul_ne_zero s.regular s.scale_ne)
  linear_combination K m u*h₂ + scaleX m u*h₃ - R m u*scaleX m u*h₁

end Raw

end PositiveCycles.ExactFrame
