/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Action

/-! # A source used exactly once determines a single reaction vector -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def uses (i j : ℕ) : Network → ℕ
  | [] => 0
  | a :: N => (if a.i = i ∧ a.j = j then 1 else 0) + uses i j N

def Single (i j : ℕ) (x y : ℝ) : Prop :=
  ∃ (r : ℝ) (k l : ℕ), 0 < r ∧ k+l ≤ 3 ∧ x = r*(k-i) ∧ y = r*(l-j)

variable {N : Network} {i j : ℕ}

theorem Single.swap {x y : ℝ} (h : Single i j x y) : Single j i y x := by
  obtain ⟨r,k,l,hr,hkl,hx,hy⟩ := h
  exact ⟨r,l,k,hr,by omega,hy,hx⟩

theorem count_all (h : Admissible N) :
    uses 0 0 N + uses 1 0 N + uses 0 1 N + uses 2 0 N + uses 1 1 N + uses 0 2 N = N.length := by
  induction N with
  | nil => rfl
  | cons a N ih =>
    have ha := (h a List.mem_cons_self).2
    have hn := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hc : (a.i = 0 ∧ a.j = 0) ∨ (a.i = 1 ∧ a.j = 0) ∨ (a.i = 0 ∧ a.j = 1) ∨
        (a.i = 2 ∧ a.j = 0) ∨ (a.i = 1 ∧ a.j = 1) ∨ (a.i = 0 ∧ a.j = 2) := by omega
    rcases hc with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩ <;>
      simp [uses,hi,hj] <;> omega

theorem unused (h : uses i j N = 0) (D : Reaction → ℝ) : coeff N D i j = 0 := by
  induction N with
  | nil => rfl
  | cons a N ih =>
    by_cases ha : a.i = i ∧ a.j = j
    · simp [uses,ha] at h
    · simp only [uses,ite_eq_right ha,zero_add] at h
      simpa [coeff,ha] using ih h

theorem single_source (ha : Admissible N) (hb : SmallProducts N) (h : uses i j N = 1) :
    Single i j (coeff N Reaction.dx i j) (coeff N Reaction.dy i j) := by
  induction N with
  | nil => simp [uses] at h
  | cons a N ih =>
    by_cases he : a.i = i ∧ a.j = j
    · have hz : uses i j N = 0 := by rw [uses,ite_eq_left he] at h; omega
      refine ⟨a.rate,a.k,a.l,(ha _ List.mem_cons_self).1,hb _ List.mem_cons_self,?_,?_⟩
      · simp only [coeff,List.map_cons,List.sum_cons,ite_eq_left he]
        change a.dx + coeff N Reaction.dx i j = _
        rw [unused hz Reaction.dx,add_zero,Reaction.dx,he.1]
      · simp only [coeff,List.map_cons,List.sum_cons,ite_eq_left he]
        change a.dy + coeff N Reaction.dy i j = _
        rw [unused hz Reaction.dy,add_zero,Reaction.dy,he.2]
    · rw [uses,ite_eq_right he,zero_add] at h
      simpa [coeff,he] using ih (fun b h' => ha b (List.mem_cons_of_mem _ h'))
        (fun b h' => hb b (List.mem_cons_of_mem _ h')) h

end PositiveCycles.Examples
