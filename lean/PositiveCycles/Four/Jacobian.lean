/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Slope
import Mathlib.Tactic.Ring

/-! # The determinant and trace of a singular point in slope coordinates -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

namespace Form

variable (m : Form)

theorem det_formula (u x : ℝ) :
    m.field.det (x,x*u) =
      (m.C u+2*x*m.J u)*(m.C u+x*m.J u+m.A' u-x*m.B' u) -
      (-m.a02+x*(m.a11+2*m.a02*u))*(m.A u-2*x*m.B u) := by
  simp only [field,Field.det,Quad.dx,Quad.dy,A,B,A',B',C,J]
  ring

theorem trace_formula (u x : ℝ) :
    m.field.trace (x,x*u) = 2*m.C u+3*x*m.J u+m.A' u-x*m.B' u := by
  simp only [field,Field.trace,Quad.dx,Quad.dy,C,J,A',B']
  ring

theorem det_at_zero {u x : ℝ} (hx : x ≠ 0) (h : Equilibrium m.field (x,x*u)) :
    m.field.det (x,x*u) = x*m.D' u := by
  obtain ⟨he,hf⟩ := (m.zero_iff u x hx).mp h
  rw [m.det_formula,D',he,hf]
  ring

theorem trace_at_zero {u x : ℝ} (hx : x ≠ 0) (h : Equilibrium m.field (x,x*u)) :
    m.field.trace (x,x*u) = m.A' u-x*m.B' u+x*m.J u := by
  rw [m.trace_formula,((m.zero_iff u x hx).mp h).1]
  ring

theorem quadratic_chord (u v : ℝ) :
    (v-u)*(m.D' v + m.D' u) = 2*(m.D v - m.D u) := by
  unfold D' D A B C J A' B'
  ring

end Form

end Four
end PositiveCycles
