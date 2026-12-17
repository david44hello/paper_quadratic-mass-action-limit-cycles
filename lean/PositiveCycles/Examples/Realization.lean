/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Action
import Mathlib.Tactic.Linarith

/-! # Realization of quadratic coefficient pairs by admissible arrows -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def nextCount (i : ℕ) (c : ℝ) := if 0 < c then i+1 else i-1

def xStep (i j : ℕ) (c : ℝ) : Network :=
  if c = 0 then [] else [⟨i,j,nextCount i c,j,|c|⟩]

def yStep (i j : ℕ) (c : ℝ) : Network :=
  if c = 0 then [] else [⟨i,j,i,nextCount j c,|c|⟩]

def term (i j : ℕ) (a b : ℝ) : Network := xStep i j a ++ yStep i j b

theorem step_eq (i : ℕ) (c : ℝ) (h : i = 0 → 0 ≤ c) :
    |c| * ((nextCount i c : ℝ)-i) = c := by
  unfold nextCount
  split
  · rename_i hc
    simp [abs_of_pos hc]
  · rename_i hc
    by_cases hz : c = 0
    · simp [hz]
    have hpos : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr
      (fun hi => hz (le_antisymm (le_of_not_gt hc) (h hi)))
    rw [abs_of_nonpos (le_of_not_gt hc),Nat.cast_sub hpos,Nat.cast_one]
    ring

theorem term_ok {i j : ℕ} (h : i+j ≤ 2) (a b : ℝ) : Admissible (term i j a b) := by
  apply Admissible.append
  · unfold xStep
    split
    · simp [Admissible]
    · rename_i ha; simp [Admissible,h,abs_pos.mpr ha]
  · unfold yStep
    split
    · simp [Admissible]
    · rename_i hb; simp [Admissible,h,abs_pos.mpr hb]

theorem term_dx (i j : ℕ) (a b : ℝ) (l m : ℕ) (ha : i = 0 → 0 ≤ a) :
    coeff (term i j a b) Reaction.dx l m = if i = l ∧ j = m then a else 0 := by
  rw [term,coeff_add]
  have hzero : coeff (yStep i j b) Reaction.dx l m = 0 := by
    unfold yStep
    split <;> simp [coeff,Reaction.dx]
  rw [hzero,add_zero]
  unfold xStep
  split
  · rename_i h; simp [coeff,h]
  · simp [coeff,Reaction.dx,step_eq i a ha]

theorem term_dy (i j : ℕ) (a b : ℝ) (l m : ℕ) (hb : j = 0 → 0 ≤ b) :
    coeff (term i j a b) Reaction.dy l m = if i = l ∧ j = m then b else 0 := by
  rw [term,coeff_add]
  have hzero : coeff (xStep i j a) Reaction.dy l m = 0 := by
    unfold xStep
    split <;> simp [coeff,Reaction.dy]
  rw [hzero,zero_add]
  unfold yStep
  split
  · rename_i h; simp [coeff,h]
  · simp [coeff,Reaction.dy,step_eq j b hb]

def realize (f : Field) : Network :=
  term 0 0 f.P.c f.Q.c ++ term 1 0 f.P.x f.Q.x ++ term 0 1 f.P.y f.Q.y ++
  term 2 0 f.P.xx f.Q.xx ++ term 1 1 f.P.xy f.Q.xy ++ term 0 2 f.P.yy f.Q.yy

theorem realize_ok (f : Field) : Admissible (realize f) := by
  unfold realize
  repeat' first | exact term_ok (by decide) _ _ | apply Admissible.append

theorem realize_exact {f : Field} (h : Kinetic f) : massAction (realize f) = f := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hx (l m : ℕ) : coeff (realize f) Reaction.dx l m =
      (if l = 0 ∧ m = 0 then f.P.c else 0) + (if l = 1 ∧ m = 0 then f.P.x else 0) +
      (if l = 0 ∧ m = 1 then f.P.y else 0) + (if l = 2 ∧ m = 0 then f.P.xx else 0) +
      (if l = 1 ∧ m = 1 then f.P.xy else 0) + (if l = 0 ∧ m = 2 then f.P.yy else 0) := by
    simp only [realize,coeff_add]
    rw [term_dx 0 0 f.P.c f.Q.c _ _ (fun _ => h₁),
      term_dx 1 0 f.P.x f.Q.x _ _ (by simp),
      term_dx 0 1 f.P.y f.Q.y _ _ (fun _ => h₂),
      term_dx 2 0 f.P.xx f.Q.xx _ _ (by simp),
      term_dx 1 1 f.P.xy f.Q.xy _ _ (by simp),
      term_dx 0 2 f.P.yy f.Q.yy _ _ (fun _ => h₃)]
    simp only [eq_comm]
  have hy (l m : ℕ) : coeff (realize f) Reaction.dy l m =
      (if l = 0 ∧ m = 0 then f.Q.c else 0) + (if l = 1 ∧ m = 0 then f.Q.x else 0) +
      (if l = 0 ∧ m = 1 then f.Q.y else 0) + (if l = 2 ∧ m = 0 then f.Q.xx else 0) +
      (if l = 1 ∧ m = 1 then f.Q.xy else 0) + (if l = 0 ∧ m = 2 then f.Q.yy else 0) := by
    simp only [realize,coeff_add]
    rw [term_dy 0 0 f.P.c f.Q.c _ _ (fun _ => h₄),
      term_dy 1 0 f.P.x f.Q.x _ _ (fun _ => h₅),
      term_dy 0 1 f.P.y f.Q.y _ _ (by simp),
      term_dy 2 0 f.P.xx f.Q.xx _ _ (fun _ => h₆),
      term_dy 1 1 f.P.xy f.Q.xy _ _ (by simp),
      term_dy 0 2 f.P.yy f.Q.yy _ _ (by simp)]
    simp only [eq_comm]
  simp [massAction,collect,hx,hy]

theorem kinetic_iff (f : Field) : Kinetic f ↔ ∃ N, Admissible N ∧ massAction N = f := by
  constructor
  · exact fun h => ⟨realize f,realize_ok f,realize_exact h⟩
  · rintro ⟨N,hN,rfl⟩
    exact kinetic_massAction hN

end PositiveCycles.Examples
