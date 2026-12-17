/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Forms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The regularity conditions are unchanged by changing the basis of the pencil -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

def wedge (v w : Z) := v.1*w.2-v.2*w.1

theorem dependence (v w : Z) : wedge v w = 0 ↔
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • v + b • w = 0 := by
  constructor
  · intro h
    by_cases hv : v.1 = 0
    · by_cases hv' : v.2 = 0
      · exact ⟨1,0,Or.inl one_ne_zero,by rw [show v = 0 from Prod.ext hv hv']; simp⟩
      refine ⟨w.2,-v.2,Or.inr (neg_ne_zero.mpr hv'),?_⟩
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,Prod.fst_zero,Prod.snd_zero]
      · unfold wedge at h
        linear_combination h
      · ring
    refine ⟨w.1,-v.1,Or.inr (neg_ne_zero.mpr hv),?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Prod.fst_zero,Prod.snd_zero]
    · ring
    · unfold wedge at h
      linear_combination -h
  · rintro ⟨a,b,h,he⟩
    have h₁ : a*v.1+b*w.1 = 0 := congrArg Prod.fst he
    have h₂ : a*v.2+b*w.2 = 0 := congrArg Prod.snd he
    unfold wedge
    rcases h with ha|hb
    · apply (mul_eq_zero.mp _).resolve_left ha
      linear_combination w.2*h₁ - w.1*h₂
    · apply (mul_eq_zero.mp _).resolve_left hb
      linear_combination v.1*h₂ - v.2*h₁

namespace Form

variable {A B : Form ℂ}

def intersects (A B : Form ℂ) (z : Z) := A.lower z = 0 ∧ B.lower z = 0

structure Regular (A B : Form ℂ) : Prop where
  infinity : ∀ v : Z, A.leading v = 0 → B.leading v = 0 → v = 0
  simple : ∀ z, intersects A B z → wedge (A.normal z) (B.normal z) ≠ 0

theorem Regular.swap (h : Regular A B) : Regular B A := by
  refine ⟨fun z a b => h.infinity z b a,?_⟩
  intro z hz he
  apply h.simple z ⟨hz.2,hz.1⟩
  unfold wedge at he ⊢
  linear_combination -he

theorem intersects_add (A B : Form ℂ) (t : ℂ) (z : Z) :
    intersects (A.addMul B t) B z ↔ intersects A B z := by
  simp only [intersects,lower,value_add]
  exact ⟨fun ⟨ha,hb⟩ => ⟨by simpa [hb] using ha,hb⟩,
    fun ⟨ha,hb⟩ => ⟨by simp [ha,hb],hb⟩⟩

theorem Regular.add (h : Regular A B) (t : ℂ) : Regular (A.addMul B t) B := by
  constructor
  · intro z ha hb
    unfold leading at ha hb
    rw [value_add,hb,mul_zero,add_zero] at ha
    exact h.infinity z ha hb
  intro z hz
  have he : wedge ((A.addMul B t).normal z) (B.normal z) = wedge (A.normal z) (B.normal z) := by
    simp only [wedge,normal,act_add,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  exact h.simple _ ((intersects_add _ _ _ _).mp hz)

end Form

theorem common_iff (f : Field) (z : Z) :
    common f z ↔ Form.intersects (matrix f.P) (matrix f.Q) z := by
  simp [Form.intersects,lower_eq,common]

theorem regular {f : Field} (hi : NoInfinity f) (ht : Transverse f) :
    Form.Regular (matrix f.P) (matrix f.Q) := by
  constructor
  · intro v hp hq
    exact hi v (by simpa [leading_eq] using hp) (by simpa [leading_eq] using hq)
  · intro z hz
    rw [normal_eq,normal_eq]
    exact ht z ((common_iff _ _).mpr hz)

end Conics
end PositiveCycles
