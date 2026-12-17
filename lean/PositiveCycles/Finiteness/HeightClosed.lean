/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Branches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Actual heights are bounded in the canonical coordinates -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

theorem profiles (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (ho : Occupied f z) (hb : 0 < f.Q.xy) :
    ∃ φ ψ : ℝ → ℝ, Matches f z.1 1 φ ∧ Matches f z.1 (-1) ψ ∧
      Slope φ (if 0 < z.1 then √(Balance.atZero f) else √(Balance.atInfinity f)) ∧
      Slope ψ (if 0 < z.1 then √(Balance.atInfinity f) else √(Balance.atZero f)) := by
  obtain ⟨c⟩ := coordinate hf hz ho hb
  have hl := c.lower_slope hf (at_focus hz)
  have hr := c.upper_slope hf (at_focus hz) hb
  rcases (focus_ne hf (at_focus hz)).lt_or_gt with h|h
  · refine ⟨c.profile,c.back,?_,?_,by rwa [ite_eq_right h.not_gt],by rwa [ite_eq_right h.not_gt]⟩
    · intro x hx hx'
      exact c.right_branch hx (mul_pos_of_neg_of_neg (by linarith only [hx']) h)
    intro x hx hx'
    exact c.left_branch hx (mul_neg_of_pos_of_neg (by linarith only [hx']) h)
  refine ⟨c.back,c.profile,?_,?_,by rwa [ite_eq_left h],by rwa [ite_eq_left h]⟩
  · intro x hx hx'
    exact c.left_branch hx (mul_neg_of_neg_of_pos (by linarith only [hx']) h)
  intro x hx hx'
  exact c.right_branch hx (mul_pos (by linarith only [hx']) h)

theorem at_zero_high (hf : Canonical f p q) : 2 < √(Balance.atZero f) := by
  have hc := hf.power.1
  have hd : 0 < f.Q.yy*(1+f.Q.yy) := by positivity
  have hs : (2:ℝ)^2 < Balance.atZero f := by
    rw [Balance.atZero,lt_div_iff₀ hd]
    linarith only
  exact (sqrt_sq (by norm_num : (0:ℝ) ≤ 2)).symm.trans_lt (sqrt_lt_sqrt (sq_nonneg _) hs)

theorem bounded (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (ho : Occupied f z) (hb : 0 < f.Q.xy) (he : Balance.atZero f ≠ Balance.atInfinity f) :
    BddAbove (tops f z) := by
  obtain ⟨φ,ψ,hl,hr,h₁,h₂⟩ := profiles hf hz ho hb
  have hu := at_zero_high hf
  have hn : √(Balance.atZero f) ≠ √(Balance.atInfinity f) := by
    have hx : 0 < Balance.atZero f := by
      have hp := hf.power.1
      unfold Balance.atZero
      positivity
    have hy : 0 < Balance.atInfinity f :=
      div_pos (sq_pos_of_pos hb) (mul_pos (sub_pos.mpr hf.power.2) (neg_pos.mpr hf.leading))
    intro h
    have hsq := congrArg (fun x : ℝ => x^2) h
    apply he
    simpa only [sq_sqrt hx.le,sq_sqrt hy.le] using hsq
  by_cases h : 0 < z.1
  · rw [ite_eq_left h] at h₁ h₂
    exact bounded_tops hf hz hl hr h₁ h₂ hn (hu.trans_le (le_max_left _ _))
  rw [ite_eq_right h] at h₁ h₂
  exact bounded_tops hf hz hl hr h₁ h₂ hn.symm (hu.trans_le (le_max_right _ _))

end PositiveCycles.Profiles
