/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Label
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # A separating direction rules out a full-rank positive kernel -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

namespace Table

variable {d : Table} {p : Point}

theorem blocked (hp : p ≠ 0) (hs : ∀ i, 0 ≤ cross p (d.v i)) : d.Result .reject := by
  rintro ⟨⟨i,j,hn⟩,q,hq,he⟩
  have hh : ∑ k, q k * cross p (d.v k) = 0 := by
    refine Eq.trans ?_ (show cross p (d.act q) = 0 by rw [he]; simp [cross])
    change _ = cross p (∑ k, q k • d.v k)
    rw [Fin.sum_univ_four,Fin.sum_univ_four]
    simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hu := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun k _ =>
    mul_nonneg (hq k).le (hs k))).mp hh
  have h (k) := (mul_eq_zero.mp (hu k (Finset.mem_univ _))).resolve_left (hq k).ne'
  apply hp
  have h₁ := h i
  have h₂ := h j
  apply Prod.ext <;> apply mul_left_cancel₀ hn <;> simp only [Prod.fst_zero,Prod.snd_zero,mul_zero]
  · unfold cross at *
    linear_combination (d.v i).1*h₂ - (d.v j).1*h₁
  · unfold cross at *
    linear_combination (d.v i).2*h₂ - (d.v j).2*h₁

end Table

def allB (a : Block Bool) : Bool := a.a && a.b && a.c && a.d
def anyB (a : Block Bool) : Bool := a.a || a.b || a.c || a.d

theorem all_iff {α : Type} {p : α → Bool} {a : Block α} :
    allB (a.map p) = true ↔ ∀ i, p (a.at4 i) = true := by
  simp only [allB,Block.map,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  exact fun h => ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩

theorem any_iff {α : Type} {p : α → Bool} {a : Block α} :
    anyB (a.map p) = true ↔ ∃ i, p (a.at4 i) = true := by
  simp only [anyB,Block.map,Bool.or_eq_true]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  rintro ⟨i,h⟩
  fin_cases i
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

def stop (v : Columns) (u : Z) : Bool :=
  decide (u ≠ 0) && (allB (v.map (fun z => decide (0 ≤ det u z))) ||
    allB (v.map (fun z => decide (det u z ≤ 0))))

def reject (v : Columns) := anyB (v.map (stop v))

theorem reject_correct {s : Data} (h : reject s.V = true) : s.asTable.Result .reject := by
  obtain ⟨i,h⟩ := any_iff.mp h
  let u := s.V.at4 i
  change stop s.V u = true at h
  simp only [stop,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,all_iff] at h
  have hn : real u ≠ 0 := by
    intro he
    have h₁ : (u.1 : ℝ) = 0 := congrArg Prod.fst he
    have h₂ : (u.2 : ℝ) = 0 := congrArg Prod.snd he
    exact h.1 (Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂))
  rcases h.2 with ha|ha
  · refine Table.blocked hn (fun j => ?_)
    change 0 ≤ cross (real u) (real (s.V.at4 j))
    rw [← real_det]
    exact_mod_cast ha j
  · refine Table.blocked (neg_ne_zero.mpr hn) (fun j => ?_)
    have he : 0 ≤ -cross (real u) (real (s.V.at4 j)) := by
      rw [neg_nonneg,← real_det]
      exact_mod_cast ha j
    convert he using 1
    simp only [Data.asTable,Function.comp_apply,cross,Prod.fst_neg,Prod.snd_neg]
    ring

end Census
end PositiveCycles
