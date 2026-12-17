/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Signs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Exact expansion of the cubic comparison and exclusion of double roots -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

namespace Form

variable (m : Form)

def D₂ := m.a02*(m.b10+m.b11)-m.b02*(m.a10+m.a11)

def N₂ := m.a02*(2*m.a20-m.b11-2*m.b10)-(m.a10+m.b02)*m.b02

def N₃ := m.a02*(m.a10+m.b02+m.a11)

def N' (u : ℝ) :=
  2*m.a02*m.B u + m.J u*m.A' u + (2*m.b02-m.a11-4*m.a02*u)*m.A u

theorem D_expansion (r u : ℝ) :
    m.D u = m.D r + (u-r)*m.D' r + (u-r)^2*m.D₂ := by
  unfold D D' D₂ A' B' A B C J
  ring

theorem N_expansion (r u : ℝ) :
    m.N u = m.N r + (u-r)*m.N' r + (u-r)^2*(m.N₃*u+(2*r*m.N₃+m.N₂)) := by
  unfold N N' N₂ N₃ A' B' A B C J
  ring

def test (c u : ℝ) := m.N u - c*m.D u

theorem test_expansion (c r u : ℝ) :
    m.test c u = m.test c r + (u-r)*(m.N' r - c*m.D' r) +
      (u-r)^2*(m.N₃*u+(2*r*m.N₃+m.N₂-c*m.D₂)) := by
  unfold test
  linear_combination m.N_expansion r u - c * m.D_expansion r u

/-- Every cubic comparison takes both signs on each of two separated projections. -/
structure TwoIntervals (m : Form) (I K : Set ℝ) : Prop where
  left : IsPreconnected I
  right : IsPreconnected K
  apart : Disjoint I K
  signs : ∀ c, BothSigns (m.test c) I ∧ BothSigns (m.test c) K

variable {m} {I K : Set ℝ}

theorem TwoIntervals.simple (h : TwoIntervals m I K) {c r : ℝ} (hz : m.test c r = 0) :
    m.N' r - c*m.D' r ≠ 0 := by
  intro h'
  apply no_square_affine h.left h.right h.apart (h.signs c).1 (h.signs c).2
    (r := r) (a := m.N₃) (b := 2*r*m.N₃+m.N₂-c*m.D₂)
  intro u
  rw [m.test_expansion c r u,hz,h',mul_zero,add_zero,zero_add]

end Form

end Four
end PositiveCycles
