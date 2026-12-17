/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.PlaneBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The quadratic system in slope and signed radius coordinates -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

/-- The two equilibria used for normalization are (0,0) and (0,1). -/
structure Form where
  a10 : ℝ
  a02 : ℝ
  a20 : ℝ
  a11 : ℝ
  b10 : ℝ
  b02 : ℝ
  b20 : ℝ
  b11 : ℝ

namespace Form

variable (m : Form)

def field : Field :=
  ⟨⟨0,m.a10,-m.a02,m.a20,m.a11,m.a02⟩,⟨0,m.b10,-m.b02,m.b20,m.b11,m.b02⟩⟩

def C (u : ℝ) := m.a10-m.a02*u
def J (u : ℝ) := m.a20+m.a11*u+m.a02*u^2
def A (u : ℝ) := m.b10-m.b02*u-u*m.C u
def B (u : ℝ) := u*m.J u-(m.b20+m.b11*u+m.b02*u^2)
def D (u : ℝ) := m.C u*m.B u + m.J u*m.A u

def A' (u : ℝ) := -m.b02-m.a10+2*m.a02*u
def B' (u : ℝ) := m.a20-m.b11+2*(m.a11-m.b02)*u+3*m.a02*u^2
def N (u : ℝ) := m.A' u*m.B u - m.A u*m.B' u + m.J u*m.A u
def D' (u : ℝ) := -m.a02*m.B u + m.C u*m.B' u +
  (m.a11+2*m.a02*u)*m.A u + m.J u*m.A' u

theorem eval_x (u x : ℝ) : m.field.P.eval (x,x*u) = x*(m.C u+x*m.J u) := by
  simp only [field,Quad.eval,C,J]
  ring

theorem eval_u (u x : ℝ) : m.field.Q.eval (x,x*u)-u*m.field.P.eval (x,x*u) =
    x*(m.A u-m.B u*x) := by
  simp only [field,Quad.eval,A,B,C,J]
  ring

theorem zero_iff (u x : ℝ) (hx : x ≠ 0) :
    Equilibrium m.field (x,x*u) ↔ m.C u = -x*m.J u ∧ m.A u = m.B u*x := by
  have hu := m.eval_u u x
  constructor
  · intro h
    have hp : m.field.P.eval (x,x*u) = 0 := congrArg Prod.fst h
    have hq : m.field.Q.eval (x,x*u) = 0 := congrArg Prod.snd h
    rw [hq,hp,mul_zero,sub_zero] at hu
    rw [m.eval_x] at hp
    have hh := (mul_eq_zero.mp hp).resolve_left hx
    exact ⟨by linear_combination hh,sub_eq_zero.mp ((mul_eq_zero.mp hu.symm).resolve_left hx)⟩
  · rintro ⟨he,hf⟩
    have hp : m.field.P.eval (x,x*u) = 0 := by rw [m.eval_x,he,neg_mul,neg_add_cancel,mul_zero]
    rw [hf,sub_self,mul_zero,hp,mul_zero,sub_zero] at hu
    exact Prod.ext hp hu

theorem slope_root {u x : ℝ} (hx : x ≠ 0) (h : Equilibrium m.field (x,x*u)) :
    m.D u = 0 := by
  obtain ⟨he,hf⟩ := (m.zero_iff u x hx).mp h
  rw [D,he,hf]
  ring

end Form

end Four
end PositiveCycles
