/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Projective gradient dependence and the affine Jacobian -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

namespace Form

variable {A B : Form ℂ}

def Bad (A B : Form ℂ) :=
  ∃ z : HPoint, z ≠ 0 ∧ A.value z = 0 ∧ B.value z = 0 ∧
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • A.act z + b • B.act z = 0

theorem act_smul (A : Form ℂ) (t : ℂ) (z : HPoint) : A.act (t • z) = t • A.act z := by
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp [act]; ring

theorem value_smul (A : Form ℂ) (t : ℂ) (z : HPoint) :
    A.value (t • z) = t^2 * A.value z := by
  simp only [value,act_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem Bad.affine (hb : Bad A B)
    (hi : ∀ v, A.leading v = 0 → B.leading v = 0 → v = 0) :
    ∃ z, intersects A B z ∧ wedge (A.normal z) (B.normal z) = 0 := by
  obtain ⟨⟨x,y,t⟩,hn,ha,hb,a,b,hab,he⟩ := hb
  have ht : t ≠ 0 := by
    rintro rfl
    have hz := hi (x,y) ha hb
    have hx : x = 0 := congrArg Prod.fst hz
    have hy : y = 0 := congrArg Prod.snd hz
    exact hn (Prod.ext hx (Prod.ext hy rfl))
  let p : Z := (t⁻¹*x,t⁻¹*y)
  have hp : ((p.1,p.2,1) : HPoint) = t⁻¹ • (x,y,t) := by simp [p,ht]
  refine ⟨p,⟨?_,?_⟩,(dependence _ _).mpr ⟨a,b,hab,?_⟩⟩
  · rw [lower,hp,value_smul,ha,mul_zero]
  · rw [lower,hp,value_smul,hb,mul_zero]
  have hz : a • A.act (p.1,p.2,1) + b • B.act (p.1,p.2,1) = 0 := by
    rw [hp,act_smul,act_smul,smul_comm a,smul_comm b,← smul_add,he,smul_zero]
  have hx := congrArg Prod.fst hz
  have hy := congrArg (fun v => v.2.1) hz
  exact Prod.ext hx hy

theorem bad_of_affine {p : Z} (h : intersects A B p) (he : wedge (A.normal p) (B.normal p) = 0) :
    Bad A B := by
  obtain ⟨a,b,hab,hv⟩ := (dependence _ _).mp he
  let z : HPoint := (p.1,p.2,1)
  refine ⟨z,by simp [z],h.1,h.2,a,b,hab,?_⟩
  have hx : a*(A.act z).1 + b*(B.act z).1 = 0 := congrArg Prod.fst hv
  have hy : a*(A.act z).2.1 + b*(B.act z).2.1 = 0 := congrArg Prod.snd hv
  have h₁ : A.value z = 0 := h.1
  have h₂ : B.value z = 0 := h.2
  refine Prod.ext hx (Prod.ext hy ?_)
  change a*(A.act z).2.2 + b*(B.act z).2.2 = 0
  simp only [value,show z.2.2 = 1 from rfl] at h₁ h₂
  linear_combination a*h₁ + b*h₂ - z.1*hx - z.2.1*hy

end Form

theorem projective_iff (f : Field) : ProjectiveBad f ↔ Form.Bad (matrix f.P) (matrix f.Q) := by
  simp [ProjectiveBad,Form.Bad,value_eq,act_eq]

theorem transverse_iff {f : Field} (hi : NoInfinity f) :
    Transverse f ↔ ¬ ProjectiveBad f := by
  rw [projective_iff]
  constructor
  · intro ht hb
    have hr := regular hi ht
    obtain ⟨z,hz,he⟩ := hb.affine hr.infinity
    exact hr.simple z hz he
  · intro hn z hz he
    apply hn
    apply Form.bad_of_affine ((common_iff f z).mp hz)
    rw [normal_eq,normal_eq]
    exact he

end Conics
end PositiveCycles
