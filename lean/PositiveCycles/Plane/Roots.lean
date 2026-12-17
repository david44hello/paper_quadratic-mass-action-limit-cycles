/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Divider
public import PositiveCycles.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Two extra real equilibria from a positive discriminant -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts

variable {f : Field}

theorem divider_roots (ha : lead f ≠ 0) (hd : 0 < discriminant f) :
    ∃ u v : ℝ, u ≠ v ∧ ∀ x : ℝ,
      lead f*x^2 + middle f*x + base f = 0 ↔ x = u ∨ x = v := by
  have hm : 0 < discrim (lead f) (middle f) (base f) := by
    simpa only [discrim,discriminant,sq] using hd
  let s := Real.sqrt (discrim (lead f) (middle f) (base f))
  have hs : 0 < s := Real.sqrt_pos.mpr hm
  have hsq : discrim (lead f) (middle f) (base f) = s*s :=
    (Real.mul_self_sqrt hm.le).symm
  refine ⟨(-middle f+s)/(2*lead f),(-middle f-s)/(2*lead f),?_,?_⟩
  · intro h
    have he := (div_left_inj' (mul_ne_zero two_ne_zero ha)).mp h
    linarith
  · simpa only [sq] using quadratic_eq_zero_iff ha hsq

theorem Axial.four (d : Axial f) (ha : lead f ≠ 0) (hd : 0 < discriminant f) :
    FourReal f := by
  classical
  obtain ⟨u,v,hne,h⟩ := divider_roots ha hd
  have h₀ : (0:Point) ≠ e₂ := fun he => (zero_ne_one : (0:ℝ) ≠ 1) (congrArg Prod.snd he)
  have hu : onDivider f u ≠ onDivider f v := fun he => hne (congrArg Prod.fst he)
  have hz : ¬ ((0:ℝ) = u ∨ 0 = v) := by
    intro he
    have hb : base f = 0 := by simpa using (h 0).mpr he
    exact (right_ne_zero_of_mul d.sign.ne) hb
  obtain ⟨hz₁,hz₂⟩ := not_or.mp hz
  have ho (p : Point) (hp : p.1 = 0) (x : ℝ) (hx : 0 ≠ x) : p ≠ onDivider f x :=
    fun he => hx (hp.symm.trans (congrArg Prod.fst he))
  refine ⟨{0,e₂,onDivider f u,onDivider f v},?_,?_⟩
  · simp [h₀,hu,ho 0 rfl u hz₁,ho 0 rfl v hz₂,ho e₂ rfl u hz₁,ho e₂ rfl v hz₂]
  · intro z
    rw [d.zero_iff,h]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    refine or_congr_right (or_congr_right ?_)
    constructor
    · rintro ⟨he,hx|hx⟩
      · exact Or.inl (he.trans (congrArg (onDivider f) hx))
      · exact Or.inr (he.trans (congrArg (onDivider f) hx))
    · rintro (rfl|rfl)
      · exact ⟨rfl,Or.inl rfl⟩
      · exact ⟨rfl,Or.inr rfl⟩

end Plane
end PositiveCycles
