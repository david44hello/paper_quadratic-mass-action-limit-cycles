/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Projective
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Cyclic pivot choices in the conic matrix -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

namespace Form

variable {A B : Form ℂ} {z : HPoint}

def rot (A : Form ℂ) : Form ℂ := ⟨A.c,A.e,A.g,A.b,A.d,A.a⟩
def turn (z : HPoint) : HPoint := (z.2.1,z.2.2,z.1)

@[simp] theorem turn_three (z : HPoint) : turn (turn (turn z)) = z := rfl
@[simp] theorem rot_three (A : Form ℂ) : A.rot.rot.rot = A := rfl
@[simp] theorem turn_zero : turn 0 = 0 := rfl

theorem turn_ne (h : z ≠ 0) : turn z ≠ 0 := fun hz => h (congrArg (turn ∘ turn) hz)

theorem act_rot (A : Form ℂ) (z : HPoint) : A.rot.act (turn z) = turn (A.act z) := by
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp only [turn,rot,act]; ring

theorem value_rot (A : Form ℂ) (z : HPoint) : A.rot.value (turn z) = A.value z := by
  simp only [value,act_rot]
  simp only [turn]
  ring

@[simp] theorem det_rot (A : Form ℂ) : A.rot.det = A.det := by
  simp only [det,rot]
  ring

@[simp] theorem mixed_rot (A B : Form ℂ) : A.rot.mixed B.rot = A.mixed B := by
  simp only [mixed,rot]
  ring

theorem det_last (h : A.act z = 0) : A.det*z.2.2 = 0 := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun x => x.2.1) h
  have h₃ := congrArg (fun x => x.2.2) h
  simp only [act,Prod.fst_zero,Prod.snd_zero,det] at h₁ h₂ h₃ ⊢
  linear_combination (A.b*A.e-A.c*A.d)*h₁ + (A.b*A.d-A.a*A.e)*h₂ + (A.a*A.c-A.b^2)*h₃

theorem det_of_null (hz : z ≠ 0) (h : A.act z = 0) : A.det = 0 := by
  by_contra hn
  have hr : A.rot.act (turn z) = 0 := by rw [act_rot,h,turn_zero]
  have hr' : A.rot.rot.act (turn (turn z)) = 0 := by rw [act_rot,hr,turn_zero]
  apply hz
  exact Prod.ext ((mul_eq_zero.mp (det_last hr)).resolve_left (by simpa using hn))
    (Prod.ext ((mul_eq_zero.mp (det_last hr')).resolve_left (by simpa using hn))
      ((mul_eq_zero.mp (det_last h)).resolve_left hn))

def NullHit (A B : Form ℂ) :=
  ∃ z : HPoint, z ≠ 0 ∧ A.act z = 0 ∧ B.value z = 0

theorem NullHit.rotate (h : A.NullHit B) : A.rot.NullHit B.rot := by
  obtain ⟨z,hz,ha,hb⟩ := h
  exact ⟨turn z,turn_ne hz,by rw [act_rot,ha,turn_zero],by rwa [value_rot]⟩

theorem null_rot (A B : Form ℂ) : A.rot.NullHit B.rot ↔ A.NullHit B :=
  ⟨fun h => h.rotate.rotate,NullHit.rotate⟩

end Form

end Conics
end PositiveCycles
