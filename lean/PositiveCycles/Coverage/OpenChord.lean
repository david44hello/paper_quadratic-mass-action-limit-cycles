/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Exclusion
public import PositiveCycles.Coverage.Separation
import Mathlib.Tactic.Linarith

/-! # The chord between two enclosed equilibria

No third equilibrium lies on this open chord. The component normal to
either isocline is nonzero at their intersection when both nests are
occupied.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {f : Field} {p q w : Point}

theorem no_third (hp : Focus f p) (hq : Equilibrium f q) (hne : p ≠ q)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ¬ Equilibrium f (p + t • (q-p)) := by
  intro he
  have hq' : Equilibrium f (p+(q-p)) := by rwa [add_sub_cancel]
  have hv := sub_ne_zero.mpr hne.symm
  have ha := right_ne_zero_of_mul (hp.angular_sign hv).ne'
  have h₁ : f.P.eval (p+t • (q-p)) = 0 := congrArg Prod.fst he
  have h₂ : f.Q.eval (p+t • (q-p)) = 0 := congrArg Prod.snd he
  rw [Collar.restriction (u := f.P) (congrArg Prod.fst hp.1) (congrArg Prod.fst hq')] at h₁
  rw [Collar.restriction (u := f.Q) (congrArg Prod.snd hp.1) (congrArg Prod.snd hq')] at h₂
  have hn := mul_ne_zero ht.1.ne' (sub_neg.mpr ht.2).ne
  have hx := neg_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hn)
  have hy := neg_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hn)
  exact ha (by simp [angular, cross, hx, hy])

theorem normal_nonzero {l : Line} (hw : w ≠ 0)
    (h : ¬InvariantBranch.Invariant f l)
    (hl : ∀ z, l.eval z = 0 → cross (f.eval z) w = 0) : l.linear w ≠ 0 := by
  intro hh
  obtain ⟨a,ha⟩ := Line.multiple hw hh
  apply h
  intro z hz
  rw [ha, hl z hz, mul_zero]

theorem cuts_chord (I : Isocline f p q) :
    ∃ t ∈ Ioo (0:ℝ) 1, I.through.eval (p + t • (q-p)) = 0 ∧
      I.divider.eval (p + t • (q-p)) = 0 := by
  let g := fun t : ℝ => I.divider.eval (p + t • (q-p))
  have hc : Continuous g := I.divider.continuous_eval.comp (by fun_prop)
  have h₀ : 0 < g 0 := by simpa [g] using I.pos
  have h₁ : g 1 < 0 := by simpa [g] using I.neg
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Ioo (g 1) (g 0) from ⟨h₁,h₀⟩)
  refine ⟨t,ht,?_,he⟩
  have hl : I.through.linear (q-p) = 0 := by
    have hL := I.left
    have hR := I.right
    simp only [Line.eval, Line.linear, Prod.fst_sub, Prod.snd_sub] at hL hR ⊢
    linarith
  rw [Line.eval_step,I.left,hl,mul_zero,add_zero]

end Coverage
end PositiveCycles
