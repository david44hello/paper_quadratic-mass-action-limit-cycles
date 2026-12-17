/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Cubic
public import PositiveCycles.Generic.Small
import Mathlib.Tactic.FieldSimp

/-! # Repeated singular members are precisely the projective obstruction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

namespace Form

variable {A B : Form ℂ} {z : HPoint}

theorem bad_iff_null (A B : Form ℂ) :
    A.Bad B ↔ B.NullHit A ∨ ∃ t, (A.addMul B t).NullHit B := by
  constructor
  · rintro ⟨z,hz,ha,hb,a,b,hab,hv⟩
    by_cases h : a = 0
    · subst a
      have hn := hab.resolve_left (not_not.mpr rfl)
      rw [zero_smul,zero_add] at hv
      exact Or.inl ⟨z,hz,(smul_eq_zero.mp hv).resolve_left hn,ha⟩
    refine Or.inr ⟨b/a,z,hz,?_,hb⟩
    rw [act_add]
    apply smul_right_injective HPoint h
    change a • (A.act z + (b/a) • B.act z) = a • (0 : HPoint)
    rw [smul_add,smul_smul,mul_div_cancel₀ _ h,smul_zero]
    exact hv
  · rintro (⟨z,hz,hb,ha⟩|⟨t,z,hz,he,hb⟩)
    · exact ⟨z,hz,ha,B.value_zero hb,0,1,Or.inr one_ne_zero,by simp [hb]⟩
    have ha := (A.addMul B t).value_zero he
    rw [value_add,hb,mul_zero,add_zero] at ha
    rw [act_add] at he
    exact ⟨z,hz,ha,hb,1,t,Or.inl one_ne_zero,by rwa [one_smul]⟩

theorem bad_iff (A B : Form ℂ) : A.Bad B ↔ A.discriminant B = 0 := by
  simp only [bad_iff_null,null_iff,discriminant_zero]

end Form

end Conics
end PositiveCycles
