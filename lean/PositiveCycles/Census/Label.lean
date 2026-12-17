/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Integers
import Mathlib.Tactic.Linarith

/-! # Integer signs give the three types of eligible diagrams -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

def tag (a b c : ℤ) : Label :=
  if a = 0 ∧ b = 0 ∧ c = 0 then .flat
  else if (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0) then .single
  else if a*c ≤ 0 then .mixed
  else .error

def classify (s : Data) (l r : Row) : Label :=
  let a := s.Q l
  let c := s.Q r
  tag a (s.Q (l.zip (· + ·) r)-a-c) c

theorem tag_correct {d : Table} {l r : Flux} {a b c : ℤ}
    (h : d.Ends l r) (ha : (d.form l r).a = a) (hb : (d.form l r).b = b)
    (hc : (d.form l r).c = c) (hn : tag a b c ≠ .error) :
    d.Result (tag a b c) := by
  have h₀ : (d.form l r).Zero ↔ (a = 0 ∧ b = 0 ∧ c = 0) := by
    simp [Form.Zero,ha,hb,hc]
  have h₁ : (d.form l r).Plus ↔ (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) := by
    rw [Form.Plus,ha,hb,hc]
    norm_cast
  have h₂ : (d.form l r).Minus ↔ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0) := by
    rw [Form.Minus,ha,hb,hc]
    norm_cast
  unfold tag at hn ⊢
  split
  · rename_i hz
    exact ⟨h.full,⟨_,h.cone.good one_pos one_pos⟩,h.cone.flat (h₀.mpr hz)⟩
  rename_i hz
  split
  · rename_i hu
    exact ⟨h.full,h.cone.uniform (mt h₀.mp hz) (hu.imp h₁.mpr h₂.mpr)⟩
  rename_i hu
  split
  · rename_i hv
    have hm : (d.form l r).Mixed := by
      refine ⟨fun hp => hu (.inl (h₁.mp hp)),fun hp => hu (.inr (h₂.mp hp)),?_⟩
      rw [ha,hc]
      exact_mod_cast hv
    exact ⟨h.full,h.cone.mixed hm⟩
  rename_i hv
  exact (hn (by rw [ite_eq_right hz,ite_eq_right hu,ite_eq_right hv])).elim

theorem classify_correct {s : Data} {l r : Row}
    (h : s.asTable.Ends (row l) (row r)) (hn : classify s l r ≠ .error) :
    s.asTable.Result (classify s l r) := by
  apply tag_correct h _ _ _ hn
  · exact (s.Q_eq l).symm
  · simp only [Table.form,Int.cast_sub,Data.Q_eq,Data.add_row]
  · exact (s.Q_eq r).symm

end Census
end PositiveCycles
