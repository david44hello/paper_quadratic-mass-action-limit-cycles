/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Binary
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The discriminant of a binary cubic, including its point at infinity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

def disc {R : Type} [CommRing R] (a b c d : R) :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

variable {a b c d : ℂ}

theorem cubic_root (ha : a ≠ 0) (b c d : ℂ) : ∃ t, a*t^3 + b*t^2 + c*t + d = 0 := by
  let p : Cubic ℂ := ⟨a,b,c,d⟩
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p.toPoly
    (by rw [Cubic.degree_of_a_ne_zero (P := p) ha]; decide)
  exact ⟨t,by simpa only [Polynomial.IsRoot,p,Cubic.toPoly,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow] using ht⟩

theorem disc_iff (a b c d : ℂ) :
    disc a b c d = 0 ↔ (a = 0 ∧ b = 0) ∨
      ∃ t : ℂ, a*t^3 + b*t^2 + c*t + d = 0 ∧ 3*a*t^2 + 2*b*t + c = 0 := by
  constructor
  · intro hd
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · exact Or.inl ⟨rfl,hb⟩
      have he : c^2 - 4*b*d = 0 := by
        apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 hb)
        unfold disc at hd
        linear_combination hd
      refine Or.inr ⟨-c/(2*b),?_,?_⟩
      · rw [zero_mul,zero_add,sq]
        exact (quadratic_eq_zero_iff_of_discrim_eq_zero hb he _).mpr rfl
      · field_simp
        ring
    let p : Cubic ℂ := ⟨a,b,c,d⟩
    obtain ⟨x,y,z,hr⟩ := (Cubic.splits_iff_roots_eq_three (P := p) (φ := RingHom.id ℂ)
      ha).mp (IsAlgClosed.splits _)
    have hb : b = a * -(x+y+z) := Cubic.b_eq_three_roots ha hr
    have hc : c = a * (x*y+x*z+y*z) := Cubic.c_eq_three_roots ha hr
    have he : d = a * -(x*y*z) := Cubic.d_eq_three_roots ha hr
    have hp : p.discr = 0 := hd
    have hn := not_and_or.mp (mt (Cubic.discr_ne_zero_iff_roots_ne ha hr).mpr
      (not_ne_iff.mpr hp))
    right
    rw [hb,hc,he]
    rcases hn with hn|hn
    · obtain rfl := not_ne_iff.mp hn
      exact ⟨x,by ring,by ring⟩
    rcases not_and_or.mp hn with hn|hn
    · obtain rfl := not_ne_iff.mp hn
      exact ⟨x,by ring,by ring⟩
    obtain rfl := not_ne_iff.mp hn
    exact ⟨y,by ring,by ring⟩
  · rintro (⟨rfl,rfl⟩|⟨t,ht,hs⟩)
    · simp [disc]
    have hc : c = -(3*a*t^2 + 2*b*t) := by linear_combination hs
    have hd : d = 2*a*t^3 + b*t^2 := by linear_combination ht - t*hs
    rw [disc,hc,hd]
    ring

namespace Form

variable {A B : Form ℂ}

theorem singular_member (A B : Form ℂ) :
    B.det = 0 ∨ ∃ t, (A.addMul B t).det = 0 := by
  by_cases hb : B.det = 0
  · exact Or.inl hb
  obtain ⟨t,ht⟩ := cubic_root hb (B.mixed A) (A.mixed B) A.det
  exact Or.inr ⟨t,by rwa [det_add]⟩

def discriminant {R : Type} [CommRing R] (A B : Form R) :=
  disc B.det (B.mixed A) (A.mixed B) A.det

theorem discriminant_zero (A B : Form ℂ) :
    discriminant A B = 0 ↔
      (B.det = 0 ∧ B.mixed A = 0) ∨
      ∃ t, (A.addMul B t).det = 0 ∧ (A.addMul B t).mixed B = 0 := by
  simp only [discriminant,disc_iff,det_add,mixed_add]

end Form

end Conics
end PositiveCycles
