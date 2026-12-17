/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Roots
public import PositiveCycles.FaceWitness
public import PositiveCycles.Targets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting and testing all four intersections by the two lines -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

theorem Line.eval_step (l : Line) (z w : Point) (t : ℝ) :
    l.eval (z + t • w) = l.eval z + t * l.linear w := by
  simp only [Line.eval, Line.linear, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem Line.parametrize {l : Line} {z w : Point} (hl : l.proper)
    (hz : l.eval z = 0) (hw : l.eval w = 0) : ∃ t : ℝ, w = z + t • l.dir := by
  have he : l.a * (w.1-z.1) + l.b * (w.2-z.2) = 0 := by
    unfold Line.eval Line.linear at *
    linarith
  rcases hl with ha | hb
  · refine ⟨(w.2 - z.2)/l.a, ?_⟩
    ext <;> simp only [Line.dir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp <;> linarith
  · refine ⟨-(w.1 - z.1)/l.b, ?_⟩
    ext <;> simp only [Line.dir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp <;> linarith

theorem proper_of_slope {l : Line} {h : ℝ} (hs : 0 < l.a + h*l.b) : l.proper := by
  by_contra hne
  unfold Line.proper at hne
  push Not at hne
  simp [hne.1, hne.2] at hs

namespace Chord
variable {f : Field} {a b h c : ℝ} {l : Line} (H : Chord f a b h c)

include H

theorem zero_axis (ha : 0 < f.P.top (1,h)) (z : Point)
    (hz : Equilibrium f z) (hline : (offset h c).eval z = 0) :
    z = axis h c a ∨ z = axis h c b := by
  have he := (offset_eq h c z).mp hline
  have hp : f.P.eval z = 0 := congrArg Prod.fst hz
  have hp' : f.P.eval (axis h c z.1) = 0 := he ▸ hp
  rw [H.first_component] at hp'
  simp only [mul_eq_zero, ha.ne', false_or, sub_eq_zero] at hp'
  rcases hp' with h₁ | h₂
  · left
    exact he.trans (congrArg _ h₁)
  · right
    exact he.trans (congrArg _ h₂)

theorem zero_second (hl : l = second f h c) (ha : 0 < f.P.top (1,h))
    {z : Point} (hz : l.eval z = 0) (hp : f.P.eval z = 0) : Equilibrium f z := by
  have he := H.factor z
  rw [← hl, hz, hp, mul_zero, mul_zero, sub_zero] at he
  have hq := (mul_eq_zero.mp he).resolve_left ha.ne'
  exact Prod.ext hp hq

theorem four_simple (hl : l = second f h c) (ha : 0 < f.P.top (1,h))
    (hd : 0 < l.a + h*l.b) (h₁ : l.eval (axis h c a) < 0)
    (h₂ : 0 < l.eval (axis h c b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (he : l.eval (axis h c t) = 0) (hlead : f.P.top l.dir ≠ 0)
    (hs : 0 < f.P.top l.dir ∨ ∃ z, l.eval z = 0 ∧ 0 < f.P.eval z) :
    FourSimple f := by
  classical
  let z := axis h c t
  let y (s : ℝ) := z + s • l.dir
  have hz : f.P.eval z < 0 := by
    unfold z
    rw [H.first_component]
    exact mul_neg_of_pos_of_neg (mul_pos ha (sub_pos.mpr ht.1)) (sub_neg.mpr ht.2)
  have hy (s) : l.eval (y s) = 0 := by
    unfold y z
    rw [Line.eval_step, he, Line.linear_dir, mul_zero, add_zero]
  have hoff (s) : (offset h c).eval (y s) = s * (l.a + h*l.b) := by
    unfold y z
    rw [Line.eval_step, offset_axis]
    simp only [offset, Line.linear, Line.dir]
    ring
  have hs' : 0 < f.P.top l.dir ∨ ∃ s, 0 < f.P.eval (y s) := by
    rcases hs with hs | ⟨w, hw, hp⟩
    · exact Or.inl hs
    · obtain ⟨s, hsw⟩ := Line.parametrize (proper_of_slope hd) he hw
      rw [hsw] at hp
      exact Or.inr ⟨s, hp⟩
  obtain ⟨u, w, huw, roots, simple⟩ := Quad.two_intersections hlead hz hs'
  have hna (s) : axis h c a ≠ y s := by
    intro heq
    exact h₁.ne ((congrArg l.eval heq).trans (hy s))
  have hnb (s) : axis h c b ≠ y s := by
    intro heq
    exact h₂.ne' ((congrArg l.eval heq).trans (hy s))
  have hneq : y u ≠ y w := by
    intro hh
    have h₀ := congrArg (offset h c).eval hh
    rw [hoff, hoff] at h₀
    exact huw (mul_right_cancel₀ hd.ne' h₀)
  have hneq' : axis h c a ≠ axis h c b := fun hh => H.ordered.ne (congrArg Prod.fst hh)
  let E : Finset Point := {axis h c a, axis h c b, y u, y w}
  have hcases (x : Point) (hx : Equilibrium f x) :
      x = axis h c a ∨ x = axis h c b ∨ x = y u ∨ x = y w := by
    have hp : f.P.eval x = 0 := congrArg Prod.fst hx
    have hq : f.Q.eval x = 0 := congrArg Prod.snd hx
    have hfac := H.factor x
    rw [← hl, hp, hq, mul_zero, mul_zero, sub_zero] at hfac
    rcases mul_eq_zero.mp hfac.symm with hax | hsec
    · rcases H.zero_axis ha x hx hax with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    obtain ⟨s, hs⟩ := Line.parametrize (proper_of_slope hd) he hsec
    rw [hs] at hp
    have hp' : f.P.eval (y s) = 0 := hp
    rcases (roots s).mp hp' with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl hs))
    · exact Or.inr (Or.inr (Or.inr hs))
  have hroot (s) (hroot : s = u ∨ s = w) : f.P.eval (y s) = 0 := (roots s).mpr hroot
  have hsimp (s) (hp : f.P.eval (y s) = 0) : f.det (y s) ≠ 0 := by
    obtain ⟨h0, hsl⟩ := simple s hp
    have hj := H.jacobian_second (z := y s) (hl ▸ hy s)
    rw [← hl, hoff] at hj
    intro hh
    rw [hh, mul_zero] at hj
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h0 hd.ne')) hsl hj.symm
  refine ⟨⟨E, ?_, ?_⟩, ?_⟩
  · simp [E, hneq, hneq', hna, hnb]
  · intro x
    simp only [E, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hcases x, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact H.left
    · exact H.right
    · exact H.zero_second hl ha (hy u) (hroot u (Or.inl rfl))
    · exact H.zero_second hl ha (hy w) (hroot w (Or.inr rfl))
  · intro x hx
    rcases hcases x hx with rfl | rfl | rfl | rfl
    · rw [H.jacobian_axis, ← hl]
      exact mul_ne_zero (by linarith [H.ordered]) h₁.ne
    · rw [H.jacobian_axis, ← hl]
      exact mul_ne_zero (by linarith [H.ordered]) h₂.ne'
    · exact hsimp _ (hroot u (Or.inl rfl))
    · exact hsimp _ (hroot w (Or.inr rfl))

end Chord
end PositiveCycles
