/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Divider
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Distribution of positive limit cycles, including nonhyperbolic cycles -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

variable {f : Field} {p q : Point} {C D : Orbit}

theorem Inside.off_line (h : Inside C p) {l : Line} (hl : l.proper) (hp : l.eval p = 0) :
    ∃ x ∈ C, l.eval x ≠ 0 := by
  obtain ⟨v, hv, hv'⟩ : ∃ v : Point, v ≠ 0 ∧ l.linear v ≠ 0 := by
    rcases hl with h₁ | h₂
    · exact ⟨(1, 0), by simp, by simpa [Line.linear] using h₁⟩
    · exact ⟨(0, 1), by simp, by simpa [Line.linear] using h₂⟩
  obtain ⟨t, _, ht⟩ := h.hit v hv
  have hne : t ≠ 0 := by
    rintro rfl
    exact h.1 (by simpa using ht)
  exact ⟨_, ht, by rw [Line.eval_step, hp, zero_add]; exact mul_ne_zero hne hv'⟩

def Line.multipleField (l : Line) (w : Point) : Field :=
  ⟨⟨l.c*w.1, l.a*w.1, l.b*w.1, 0, 0, 0⟩,
   ⟨l.c*w.2, l.a*w.2, l.b*w.2, 0, 0, 0⟩⟩

theorem Line.multiple_eval (l : Line) (w z : Point) :
    (l.multipleField w).eval z = l.eval z • w := by
  ext <;> simp [Field.eval, Line.multipleField, Quad.eval, Line.eval, Line.linear] <;> ring

namespace Isocline

def perturbation (I : Isocline f p q) := I.through.multipleField I.w

theorem fixes (I : Isocline f p q) : Equilibrium I.perturbation p ∧ Equilibrium I.perturbation q := by
  simp [Equilibrium, perturbation, Line.multiple_eval, I.left, I.right]

theorem rotation_det (I : Isocline f p q) (x : Point) :
    cross (f.eval x) (I.perturbation.eval x) = I.through.eval x ^ 2 * I.divider.eval x := by
  rw [perturbation, Line.multiple_eval]
  calc
    _ = I.through.eval x * cross (f.eval x) I.w := by simp [cross]; ring
    _ = _ := by rw [I.factor]; ring

theorem rotates_left (I : Isocline f p q) (z : QuadraticTheory) (s : JordanSlices)
    (hc : C ∈ Nest f p) : Rotates f I.perturbation C := by
  have hp := I.positive z s hc
  obtain ⟨x, hx, hn⟩ := hc.2.2.off_line I.proper I.left
  simp only [Rotates, I.rotation_det]
  exact ⟨fun y hy => mul_nonneg (sq_nonneg _) (hp y hy).le,
    x, hx, mul_pos (sq_pos_of_ne_zero hn) (hp x hx)⟩

theorem rotates_right (I : Isocline f p q) (z : QuadraticTheory) (s : JordanSlices)
    (hd : D ∈ Nest f q) : Rotates f (opposite I.perturbation) D := by
  have he : opposite I.perturbation = I.reverse.perturbation := by
    simp [opposite, perturbation, reverse, Line.multipleField, Quad.negate]
  rw [he]
  exact I.reverse.rotates_left z s hd

theorem independent (I : Isocline f p q) (z : QuadraticTheory) (s : JordanSlices) :
    IndependentTurns f p q := by
  intro C hc D hd a b
  have same (t : Bool) :
      Equilibrium (spinFor f t) p ∧ Equilibrium (spinFor f t) q := by
    have base (x : Point) (hx : Equilibrium f x) : Equilibrium (spinFor f t) x := by
      unfold Equilibrium at *
      cases t <;> simp [spinFor, spin_eval, hx]
    exact ⟨base p hc.2.1, base q hd.2.1⟩
  have h₁ := I.rotates_left z s hc
  have h₂ := I.rotates_right z s hd
  have hh (x : Point) (hx : Equilibrium I.perturbation x) : Equilibrium (opposite I.perturbation) x := by
    rw [Equilibrium, opposite_eval, show I.perturbation.eval x = 0 from hx, neg_zero]
  cases a <;> cases b
  · exact ⟨_, (same false).1, (same false).2, spin_pushes hc.1 false, spin_pushes hd.1 false⟩
  · exact ⟨_, hh _ I.fixes.1, hh _ I.fixes.2, by simpa [Pushes] using h₁, h₂⟩
  · exact ⟨_, I.fixes.1, I.fixes.2, h₁, h₂⟩
  · exact ⟨_, (same true).1, (same true).2, spin_pushes hc.1 true, spin_pushes hd.1 true⟩

end Isocline

/-- Even the whole-plane nest at p is a singleton if both positive
equilibria support cycles and the field satisfies the face inequalities. -/
theorem occupied_unique (z : QuadraticTheory) (s : JordanSlices) (r : ReturnTheory)
    (hf : Faces f) (hp : Positive p) (hq : Positive q) (hne : p ≠ q)
    (h₁ : Occupied f p) (h₂ : Occupied f q) : (Nest f p).Subsingleton := by
  have ep : Equilibrium f p := h₁.choose_spec.2.1
  have eq : Equilibrium f q := h₂.choose_spec.2.1
  have dp : 0 < f.det p := by nlinarith [z.focus f p h₁]
  have dq : 0 < f.det q := by nlinarith [z.focus f q h₂]
  obtain ⟨I⟩ := isocline_exists hp hq hne ep eq dp dq
  exact distribution_of_turns z r hne (I.independent z s)
    (approximate_positive_det hf hp hq hne ep eq dp dq) h₂

theorem positive_singleton (z : QuadraticTheory) (s : JordanSlices) (r : ReturnTheory)
    (hf : Faces f) (hne : p ≠ q) (h₁ : (PositiveNest f p).Nonempty)
    (h₂ : (PositiveNest f q).Nonempty) : ∃! C, C ∈ PositiveNest f p := by
  obtain ⟨C, hc, hp⟩ := h₁
  obtain ⟨D, hd, hq⟩ := h₂
  have hu := occupied_unique z s r hf (hp.2.positive hc.2) (hq.2.positive hd.2) hne
    ⟨C, hc.1, hp⟩ ⟨D, hd.1, hq⟩
  exact ⟨C, ⟨hc, hp⟩, fun E he => hu ⟨he.1.1, he.2⟩ ⟨hc.1, hp⟩⟩

/-- Theorem A. The explicit hypotheses are the plane-wide quadratic
distribution facts, the transverse Jordan cut and local return theory. -/
theorem distribution (z : QuadraticTheory) (s : JordanSlices) (r : ReturnTheory)
    (f : Field) (hf : Faces f) : OneEach f := by
  intro p q hne hp hq
  exact ⟨positive_singleton z s r hf hne hp hq, positive_singleton z s r hf hne.symm hq hp⟩

end PositiveCycles
