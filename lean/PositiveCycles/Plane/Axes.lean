/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Direct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Independent rotations in the two unrestricted nests -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

theorem normalized_isocline {f : Field} (h₀ : Occupied f 0) (h₁ : Occupied f e₂) :
    Nonempty (Isocline f 0 e₂) := by
  have hd := h₀.focus_direct
  have he := h₁.focus_direct
  obtain ⟨m,rfl⟩ := Four.of_zeros hd.1 he.1
  have hp := Form.pos_det hd
  have hq := Form.pos_det he
  simp only [e₂,Form.field,Field.det,Quad.dx,Quad.dy,Prod.fst_zero,Prod.snd_zero] at hp hq
  refine ⟨⟨(-m.a02,-m.b02),⟨1,0,0⟩,
    ⟨m.a02*m.b20-m.b02*m.a20,m.a02*m.b11-m.b02*m.a11,m.a02*m.b10-m.b02*m.a10⟩,
    ?_,Or.inl one_ne_zero,?_,?_,?_,?_,?_⟩⟩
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

variable {f : Field} {p q : Point} {C D : Orbit}

theorem rotates (I : Isocline f p q) (hc : C ∈ Nest f p) :
    Rotates f I.perturbation C := by
  have hp := I.positive_direct hc
  obtain ⟨x,hx,hn⟩ := hc.2.2.off_line I.proper I.left
  simp only [Rotates,I.rotation_det]
  exact ⟨fun y hy => mul_nonneg (sq_nonneg _) (hp y hy).le,
    x,hx,mul_pos (sq_pos_of_ne_zero hn) (hp x hx)⟩

theorem independent (I : Isocline f p q) : IndependentTurns f p q := by
  intro C hc D hd a b
  have same (t : Bool) :
      Equilibrium (spinFor f t) p ∧ Equilibrium (spinFor f t) q := by
    have base (x : Point) (hx : Equilibrium f x) : Equilibrium (spinFor f t) x := by
      unfold Equilibrium at *
      cases t <;> simp [spinFor,spin_eval,hx]
    exact ⟨base p hc.2.1,base q hd.2.1⟩
  have h₁ := rotates I hc
  have h₂ : Rotates f (opposite I.perturbation) D := by
    rw [show opposite I.perturbation = I.reverse.perturbation by
      simp [opposite,Isocline.perturbation,Isocline.reverse,Line.multipleField,Quad.negate]]
    exact rotates I.reverse hd
  have hh (x : Point) (hx : Equilibrium I.perturbation x) : Equilibrium (opposite I.perturbation) x := by
    rw [Equilibrium,opposite_eval,show I.perturbation.eval x = 0 from hx,neg_zero]
  cases a <;> cases b
  · exact ⟨_,(same false).1,(same false).2,spin_pushes hc.1 false,spin_pushes hd.1 false⟩
  · exact ⟨_,hh _ I.fixes.1,hh _ I.fixes.2,by simpa [Pushes] using h₁,h₂⟩
  · exact ⟨_,I.fixes.1,I.fixes.2,h₁,h₂⟩
  · exact ⟨_,(same true).1,(same true).2,spin_pushes hc.1 true,spin_pushes hd.1 true⟩

end Plane
end PositiveCycles
