/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Circle
public import PositiveCycles.ChartConsequences
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The two positive indices in the classical examples

The Songling parameters are fixed. The same nullcline description
and nonreal eigenvalue inequalities hold throughout the closed
parameter box for the Chen and Wang family.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace ClassicalChart

open Charts

variable {a : Data} {f g : Field} {L : Charts.Change} {w : Point} {s : ℝ}

theorem classical_equations (a : Data) (x y : ℝ) :
    a.field.eval (x,y) =
      (a.lam*x-y-a.A*x^2+a.c*x*y+y^2, x*(1+a.d*x-a.M*y)) := by
  apply Prod.ext <;> simp only [Field.eval, Data.field, Quad.eval] <;> ring

theorem nullcline_iff (ha : Family a) (z : Point) :
    a.field.Q.eval z = 0 ↔ z.1 = 0 ∨ z.2 = a.k+a.h*z.1 := by
  rw [second_factor,mul_eq_zero]
  apply or_congr Iff.rfl
  refine ⟨on_nullcline ha,?_⟩
  intro he
  have hm := (zero_lt_one.trans ha.parameters.1).ne'
  simp only [Line.eval,Line.linear,nullcline,he,Data.k,Data.h]
  field_simp
  ring

private theorem traces (ha : Family a) :
    a.lam^2 < 4 ∧ (a.lam+a.c)^2 < 4*(a.M-1) := by
  rcases ha with rfl | ⟨u,v,hu,hv,rfl⟩
  · norm_num [song]
  · rw [abs_le] at hu hv
    simp only [chen]
    have h₁ : (-1:ℝ) < -v := by linarith
    have h₂ : -v < 1 := by linarith
    have h₃ : (-2:ℝ) < -v+(1-u) := by linarith
    have h₄ : -v+(1-u) < 2 := by linarith
    constructor
    · nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
    · nlinarith [mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)]

theorem classical_foci (ha : Family a) :
    Focus a.field 0 ∧ Focus a.field (0,1) ∧
      LocalIndex a.field 0 1 ∧ LocalIndex a.field (0,1) 1 := by
  obtain ⟨_,h₁,h₂,he⟩ := classical_roots a ha
  have hp := (he 0).mpr (Or.inl rfl)
  have hq := (he (0,1)).mpr (Or.inr rfl)
  have dp : 0 < a.field.det 0 := h₁.symm ▸ zero_lt_one
  have dq : 0 < a.field.det (0,1) := h₂.symm ▸ sub_pos.mpr ha.parameters.1
  have ht : a.field.trace 0 = a.lam := by simp [Field.trace,Data.field,Quad.dx,Quad.dy]
  have hu : a.field.trace (0,1) = a.lam+a.c := by simp [Field.trace,Data.field,Quad.dx,Quad.dy]
  refine ⟨⟨hp,?_⟩,⟨hq,?_⟩,?_,?_⟩
  · rw [h₁,ht,mul_one]; exact (traces ha).1
  · rw [h₂,hu]; exact (traces ha).2
  · simpa only [Real.sign_of_pos dp] using simple_index hp dp.ne'
  · simpa only [Real.sign_of_pos dq] using simple_index hq dq.ne'

end ClassicalChart

end Coverage
end PositiveCycles
