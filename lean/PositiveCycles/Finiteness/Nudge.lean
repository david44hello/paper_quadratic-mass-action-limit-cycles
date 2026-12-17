/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.ChartTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A linear pencil retains the quadratic part and avoids both zero traces -/

@[expose] public section
noncomputable section
namespace PositiveCycles.ExactFrame
open Set Filter Topology Charts Four Plane

variable {f : Field} {p q : Point} {m : Form} {u : ℝ}

def nudge (m : Form) (t : ℝ) : Form :=
  {m with a10 := m.a10 + t*(-m.a02), b10 := m.b10 + t*(-m.b02)}

def beam (m : Form) : Field := ⟨⟨0,-m.a02,0,0,0,0⟩,⟨0,-m.b02,0,0,0,0⟩⟩

theorem nudge_eq (m : Form) (t : ℝ) :
    (nudge m t).field = pencil m.field (beam m) t := by
  simp [Form.field,nudge,pencil,Quad.pencil,beam]

theorem Loaded.isocline (d : Loaded m) :
    ∃ I : Isocline m.field 0 e₂, I.perturbation = beam m := by
  have hd := d.first.focus_direct
  have he := d.other.focus_direct
  have hp := Form.pos_det hd
  have hq := Form.pos_det he
  simp only [e₂,Form.field,Field.det,Quad.dx,Quad.dy,Prod.fst_zero,Prod.snd_zero] at hp hq
  refine ⟨⟨(-m.a02,-m.b02),⟨1,0,0⟩,
    ⟨m.a02*m.b20-m.b02*m.a20,m.a02*m.b11-m.b02*m.a11,m.a02*m.b10-m.b02*m.a10⟩,
    ?_,Or.inl one_ne_zero,?_,?_,?_,?_,?_⟩,by simp [Isocline.perturbation,Line.multipleField,beam]⟩
  · intro h
    have h₁ : m.a02 = 0 := neg_eq_zero.mp (congrArg Prod.fst h)
    have h₂ : m.b02 = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
    simp [h₁,h₂] at hp
  · simp [Line.eval,Line.linear]
  · simp [Line.eval,Line.linear,e₂]
  · simp only [Line.eval,Line.linear,Prod.fst_zero,Prod.snd_zero]
    linarith only [hp]
  · simp only [Line.eval,Line.linear,e₂]
    linarith only [hq]
  · intro z
    simp only [Form.field,Field.eval,Quad.eval,cross,Line.eval,Line.linear]
    ring


theorem Loaded.shift (d : Loaded m) : ∃ t : ℝ,
    Loaded (nudge m t) ∧ (nudge m t).field.trace 0 ≠ 0 ∧
      (nudge m t).field.trace e₂ ≠ 0 := by
  obtain ⟨C,hc,a,ha⟩ := Weighted.arrange_pair d.many
  obtain ⟨I,hI⟩ := d.isocline
  have hr := Plane.rotates I hc
  rw [hI] at hr
  obtain ⟨H,r,hn,hH,hpush⟩ : ∃ (H : Field) (r : ℝ), r ≠ 0 ∧
      (∀ t, pencil m.field H t = (nudge m (t*r)).field) ∧ Pushes m.field H C a := by
    cases a
    · refine ⟨opposite (beam m),-1,neg_ne_zero.mpr one_ne_zero,?_,by simpa [Pushes] using hr⟩
      intro t
      rw [nudge_eq,mul_neg_one]
      simpa only [neg_neg] using opposite_pencil m.field (beam m) (-t)
    · exact ⟨beam m,1,one_ne_zero,fun t => by rw [mul_one,nudge_eq],hr⟩
  have hx : r*(-m.a02) ≠ 0 := mul_ne_zero hn (neg_ne_zero.mpr d.axis.normal)
  obtain ⟨t,hp,hq,h₀,h₁⟩ := ((ha H hpush).and
    (((pencil_tendsto m.field H).eventually d.stable).and
      ((small_nonzero (m.field.trace 0) _ hx).and (small_nonzero (m.field.trace e₂) _ hx)))).exists
  rw [hH] at hp hq
  let n := nudge m (t*r)
  have he₀ : Equilibrium n.field 0 := by
    change n.field.eval (0,0) = 0
    simp [n.axis_eval]
  have he₁ : Equilibrium n.field e₂ := by simp [Equilibrium,e₂,n.axis_eval]
  have he (z : Point) : n.field.trace z = m.field.trace z + t*(r*(-m.a02)) := by
    simp only [Field.trace,Quad.dx,Quad.dy,n,nudge,Form.field]
    ring
  exact ⟨t*r,⟨hp.not_singleton he₀,hq he₁⟩,by rw [he]; exact h₀,by rw [he]; exact h₁⟩

end PositiveCycles.ExactFrame
