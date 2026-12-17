/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Rotate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A rank-two singular conic and its kernel vector -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

namespace Form

variable {A B : Form ℂ} {z : HPoint}

def minor (A : Form ℂ) := A.a*A.c - A.b^2
def pole (A : Form ℂ) : HPoint :=
  (A.b*A.e-A.c*A.d,A.b*A.d-A.a*A.e,A.minor)

theorem action_pole (A : Form ℂ) : A.act A.pole = (0,0,A.det) := by
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp only [act,pole,minor,det]; ring

theorem pole_value (A B : Form ℂ) :
    B.value A.pole =
      A.minor * A.mixed B - A.det*(A.c*B.a + A.a*B.c - 2*A.b*B.b) := by
  simp only [value,act,minor,mixed,pole,det]
  ring

theorem pole_rel (h : A.act z = 0) : A.minor • z = z.2.2 • A.pole := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun x => x.2.1) h
  simp only [act,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp only [pole,minor,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination A.c*h₁ - A.b*h₂
  · linear_combination A.a*h₂ - A.b*h₁
  · ring

theorem pivot_iff (hm : A.minor ≠ 0) :
    A.NullHit B ↔ A.det = 0 ∧ A.mixed B = 0 := by
  constructor
  · rintro ⟨z,hz,ha,hb⟩
    have hd := det_of_null hz ha
    have he := pole_rel ha
    have hn : z.2.2 ≠ 0 := by
      intro h
      rw [h,zero_smul] at he
      exact hz ((smul_eq_zero.mp he).resolve_left hm)
    have hv := congrArg B.value he
    rw [value_smul,value_smul,hb,pole_value,hd,zero_mul,sub_zero,mul_zero] at hv
    exact ⟨hd,(mul_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left
      (pow_ne_zero _ hn))).resolve_left hm⟩
  · rintro ⟨hd,he⟩
    refine ⟨A.pole,fun h => hm (congrArg (fun x => x.2.2) h),?_,?_⟩
    · rw [action_pole,hd]; rfl
    · rw [pole_value,hd,he,mul_zero,zero_mul,sub_zero]

end Form

end Conics
end PositiveCycles
