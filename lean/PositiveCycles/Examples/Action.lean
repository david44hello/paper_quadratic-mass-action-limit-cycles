/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Network
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Collecting the six monomials and testing both faces -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

variable {N M : Network} {i j : ℕ}

theorem Admissible.append (h : Admissible N) (g : Admissible M) : Admissible (N ++ M) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (g a)

@[simp] theorem coeff_add (N M : Network) (D : Reaction → ℝ) (i j : ℕ) :
    coeff (N ++ M) D i j = coeff N D i j + coeff M D i j := by
  simp [coeff]

theorem eval_cons (a : Reaction) (h : a.i+a.j ≤ 2) (N : Network) (D : Reaction → ℝ)
    (z : Point) :
    (collect (a::N) D).eval z = D a*z.1^a.i*z.2^a.j + (collect N D).eval z := by
  have hcases : (a.i = 0 ∧ a.j = 0) ∨ (a.i = 1 ∧ a.j = 0) ∨ (a.i = 0 ∧ a.j = 1) ∨
      (a.i = 2 ∧ a.j = 0) ∨ (a.i = 1 ∧ a.j = 1) ∨ (a.i = 0 ∧ a.j = 2) := by omega
  rcases hcases with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩ <;>
    simp [collect,Quad.eval,coeff,hi,hj] <;> ring

theorem massAction_eval (N : Network) (h : Admissible N) (z : Point) :
    (massAction N).eval z = (N.map (fun a => contribution a z)).sum := by
  induction N with
  | nil => simp [massAction,collect,coeff,Field.eval,Quad.eval,Prod.mk_zero_zero]
  | cons a N ih =>
    have ha := (h a List.mem_cons_self).2
    have hN : Admissible N := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons,List.sum_cons,← ih hN]
    simp only [massAction,Field.eval,eval_cons a ha,contribution,Reaction.dx,Reaction.dy]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

theorem coeff_nonneg (h : Admissible N) {D : Reaction → ℝ}
    (hd : ∀ a ∈ N, a.i = i → a.j = j → 0 < a.rate → 0 ≤ D a) : 0 ≤ coeff N D i j := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  split
  · rename_i he
    exact hd a ha he.1 he.2 (h a ha).1
  · exact le_rfl

theorem kinetic_massAction (h : Admissible N) : Kinetic (massAction N) := by
  have hx (j) : 0 ≤ coeff N Reaction.dx 0 j := by
    apply coeff_nonneg h
    intro a _ hi _ hr
    simp only [Reaction.dx,hi,Nat.cast_zero,sub_zero]
    positivity
  have hy (i) : 0 ≤ coeff N Reaction.dy i 0 := by
    apply coeff_nonneg h
    intro a _ _ hj hr
    simp only [Reaction.dy,hj,Nat.cast_zero,sub_zero]
    positivity
  exact ⟨hx 0,hx 1,hx 2,hy 0,hy 1,hy 2⟩

theorem kinetic_faces {f : Field} (h : Kinetic f) : Faces f := by
  obtain ⟨hc,hy,hyy,hc',hx,hxx⟩ := h
  constructor
  · intro y h
    simp [Quad.eval]
    positivity
  · intro x h
    simp [Quad.eval]
    positivity

theorem strictly_weaker : ∃ f : Field, Faces f ∧ ¬ Kinetic f := by
  refine ⟨⟨⟨1,0,-2,0,0,1⟩,⟨0,0,0,0,0,0⟩⟩,⟨?_,?_⟩,?_⟩
  · intro y _
    simp only [Quad.eval]
    linarith [sq_nonneg (y-1)]
  · simp [Quad.eval]
  · norm_num [Kinetic]

end PositiveCycles.Examples
