/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Lines
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Each line of a singular member contributes two distinct points -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

theorem two_roots {a b c : ℂ} (ha : a ≠ 0)
    (hs : ∀ t : ℂ, a*(t*t)+b*t+c = 0 → 2*a*t+b ≠ 0) :
    ∃ u v : ℂ, u ≠ v ∧ ∀ t, a*(t*t)+b*t+c = 0 ↔ t = u ∨ t = v := by
  obtain ⟨s,he⟩ := square_root (discrim a b c)
  rw [sq] at he
  refine ⟨_,_,?_,quadratic_eq_zero_iff ha he.symm⟩
  intro h
  have hn := hs _ ((quadratic_eq_zero_iff ha he.symm _).mpr (Or.inl rfl))
  have hm := mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) ha
  apply hn
  rw [mul_div_cancel₀ _ hm]
  linear_combination (div_left_inj' hm).mp h / 2

namespace Form

variable {A B : Form ℂ}

theorem Regular.line_count (h : A.Regular B) (l : Cut)
    (hl : ∀ z, l.eval z = 0 → A.lower z = 0) :
    ∃ E : Finset Z, E.card = 2 ∧ ∀ z, z ∈ E ↔ l.eval z = 0 ∧ B.lower z = 0 := by
  classical
  obtain ⟨z,hz⟩ := l.base
  let v := l.direction
  have hm (x : Z) (hx : l.eval x = 0) : A.leading v = 0 ∧ dot (A.normal x) v = 0 :=
    vanishes_along fun t => hl _ ((l.along x t).trans hx)
  have hb : B.leading v ≠ 0 := fun he => l.direction_ne (h.infinity v (hm z hz).1 he)
  have ht (t : ℂ) (hr : B.leading v*(t*t)+2*dot (B.normal z) v*t+B.lower z = 0) :
      2*B.leading v*t+2*dot (B.normal z) v ≠ 0 := by
    intro he
    have hx : l.eval (z+t • v) = 0 := (l.along z t).trans hz
    apply h.simple _ ⟨hl _ hx,(B.along _ _ _).trans hr⟩
    exact wedge_zero l.direction_ne (hm _ hx).2
      ((mul_eq_zero.mp ((B.slope z v t).trans he)).resolve_left two_ne_zero)
  obtain ⟨r,s,hne,he⟩ := two_roots hb ht
  have hne' := (l.inj z).ne hne
  refine ⟨{l.through z r,l.through z s},by simp [hne'],?_⟩
  intro x
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨(l.along _ _).trans hz,(B.along z v r).trans ((he _).mpr (Or.inl rfl))⟩
    · exact ⟨(l.along _ _).trans hz,(B.along z v s).trans ((he _).mpr (Or.inr rfl))⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨t,rfl⟩ := Cut.param hz hx
    exact ((he t).mp ((B.along z v t).symm.trans hy)).imp
      (congrArg (l.through z)) (congrArg (l.through z))

theorem Regular.no_both (h : A.Regular B) {l m : Cut} {c : ℂ} (hc : c ≠ 0)
    (he : ∀ z, c*A.lower z = l.eval z * m.eval z)
    (z : Z) (hl : l.eval z = 0) (hm : m.eval z = 0) (hb : B.lower z = 0) : False := by
  have ha := (mul_eq_zero.mp ((he z).trans (by rw [hl,zero_mul]))).resolve_left hc
  apply h.simple z ⟨ha,hb⟩
  let v := ((B.normal z).2,-(B.normal z).1)
  have hsym (k : Cut) (hk : k.eval z = 0) :
      k.eval (z + (1:ℂ) • v) = -k.eval (z + (-1:ℂ) • v) := by
    simp only [Cut.eval,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hk ⊢
    linear_combination 2*hk
  have heq : A.lower (z + (1:ℂ) • v) = A.lower (z + (-1:ℂ) • v) := by
    apply mul_left_cancel₀ hc
    rw [he,he,hsym l hl,hsym m hm,neg_mul_neg]
  rw [along,along] at heq
  have hd : dot (A.normal z) v = 0 := by linear_combination heq / 4
  simp only [dot,v,wedge] at hd ⊢
  linear_combination hd

end Form

end Conics
end PositiveCycles
