/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Parameter
public import PositiveCycles.Examples.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Realizing the conjugate field with eight algebraic rates -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

variable {k : ℝ}

theorem eight_steps (k : ℝ) : DistinctSteps (eight k) ∧ SmallProducts (eight k) := by
  norm_num [DistinctSteps,SmallProducts,eight]

theorem eight_field (k : ℝ) : massAction (eight k) = eightField k := by
  norm_num [massAction,collect,coeff,eight,Reaction.dx,Reaction.dy,eightField]

theorem eight_ok (hk : 2 < k) (hk' : k < 3) : Admissible (eight k) := by
  obtain ⟨hb,_,_,hc,_,hu⟩ := parameter_bounds hk.le hk'.le
  have hkp : 0 < k := by linarith
  intro a ha
  simp only [eight,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor
  all_goals dsimp only
  all_goals first | omega | positivity

theorem algebraic_div {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (a/b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv

theorem eight_algebraic (hk : IsAlgebraic ℚ k) : AlgebraicRates (eight k) := by
  have h₁ : IsAlgebraic ℚ (1 : ℝ) := isAlgebraic_one
  have h₂ : IsAlgebraic ℚ (2 : ℝ) := by simpa using isAlgebraic_ratCast ℚ (A := ℝ) 2
  have h₃ : IsAlgebraic ℚ (3 : ℝ) := by simpa using isAlgebraic_ratCast ℚ (A := ℝ) 3
  have h₆ : IsAlgebraic ℚ (6 : ℝ) := by simpa using isAlgebraic_ratCast ℚ (A := ℝ) 6
  have h₈ : IsAlgebraic ℚ (8 : ℝ) := by simpa using isAlgebraic_ratCast ℚ (A := ℝ) 8
  have h₁₀ : IsAlgebraic ℚ (10 : ℝ) := by simpa using isAlgebraic_ratCast ℚ (A := ℝ) 10
  have h₁₂ : IsAlgebraic ℚ (12 : ℝ) := by simpa using isAlgebraic_ratCast ℚ (A := ℝ) 12
  have hm : IsAlgebraic ℚ μ := algebraic_div h₁ (h₁₀.pow 12)
  have hb : IsAlgebraic ℚ (B k) := (hk.add h₆).sub (algebraic_div (h₆.add hm) hk)
  have ha : IsAlgebraic ℚ (A k) := algebraic_div (((h₁₂.add (h₃.mul hm)).sub hk).sub hb)
    (h₁₂.add (h₂.mul hm))
  have hc : IsAlgebraic ℚ (C k) := (h₁.sub ha).mul ((h₁₀.add (h₃.mul hm)).sub
    ((h₈.add (h₂.mul hm)).mul ha))
  have hu : IsAlgebraic ℚ (U k) := ((h₈.add (h₂.mul hm)).sub
    ((h₁₂.add (h₂.mul hm)).mul hk)).add ((h₆.add hk).mul (hk.pow 2))
  intro a h
  simp only [eight,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact algebraic_div hc hb
  · exact hk
  · exact hb
  · exact (h₂.mul hk).mul hb
  · exact hk.pow 2
  · exact algebraic_div hu hb
  · exact hb.pow 2
  · exact (hk.add h₆).mul hb


end PositiveCycles.Examples
