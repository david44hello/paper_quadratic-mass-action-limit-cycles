/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Reject
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Checking a pair of proposed extreme rays -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

def rankTest (v : Columns) := anyB (v.map fun u => decide (det v.a u ≠ 0))

def endTest (v : Columns) (l : Row) :=
  decide (applyZ v l = 0) && allB (l.map fun x => decide (0 ≤ x)) &&
    anyB (l.map fun x => decide (x = 0))

def spans (l r : Row) := allB ((l.zip (· + ·) r).map fun x => decide (0 < x))

def verified (v : Columns) (l r : Row) :=
  rankTest v && endTest v l && endTest v r && spans l r

variable {s : Data} {l r : Row}

theorem rank_sound (h : rankTest s.V = true) : s.asTable.Full := by
  obtain ⟨j,hj⟩ := any_iff.mp h
  refine ⟨0,j,?_⟩
  change cross (real s.V.a) (real (s.V.at4 j)) ≠ 0
  rw [← real_det]
  exact_mod_cast (of_decide_eq_true hj)

theorem end_sound (h : endTest s.V l = true) :
    s.asTable.act (row l) = 0 ∧ (∀ i, 0 ≤ row l i) ∧ ∃ i, row l i = 0 := by
  simp only [endTest,Bool.and_eq_true,all_iff,any_iff,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,i,hi⟩ := h
  refine ⟨by rw [Data.act_eq,ha]; simp [real,Prod.mk_zero_zero],fun j => ?_,i,?_⟩
  · unfold row
    exact_mod_cast hb j
  · simp [row,hi]

theorem verified_sound (h : verified s.V l r = true) : s.asTable.Ends (row l) (row r) := by
  simp only [verified,Bool.and_eq_true,spans,all_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,hl⟩,hr⟩,hp⟩ := h
  obtain ⟨he,hn,hz⟩ := end_sound (s := s) hl
  obtain ⟨he',hn',hz'⟩ := end_sound (s := s) hr
  refine ⟨rank_sound hd,he,he',fun i => ⟨hn i,hn' i,?_⟩,hz',hz⟩
  specialize hp i
  rw [Block.zip_at] at hp
  unfold row
  exact_mod_cast hp

def check (s : Data) (l r : Row) : Label :=
  if verified s.V l r then classify s l r else .error

theorem check_sound (h : check s l r ≠ .error) : s.asTable.Result (check s l r) := by
  unfold check at *
  split at h
  · rename_i hv
    rw [ite_eq_left hv]
    exact classify_correct (verified_sound hv) h
  exact (h rfl).elim

end Census
end PositiveCycles
