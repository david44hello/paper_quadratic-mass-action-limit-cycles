/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Cases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The finite four-column calculation with exact signed integers -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

structure Block (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq, Repr

namespace Block
variable {α β γ : Type}

def at4 (v : Block α) : Fin 4 → α := ![v.a,v.b,v.c,v.d]
def map (f : α → β) (v : Block α) : Block β := ⟨f v.a,f v.b,f v.c,f v.d⟩
def zip (f : α → β → γ) (v : Block α) (w : Block β) : Block γ :=
  ⟨f v.a w.a, f v.b w.b, f v.c w.c, f v.d w.d⟩

theorem map_at (f : α → β) (v : Block α) (i : Fin 4) : (v.map f).at4 i = f (v.at4 i) := by
  fin_cases i <;> rfl

theorem zip_at (f : α → β → γ) (v : Block α) (w : Block β) (i : Fin 4) :
    (v.zip f w).at4 i = f (v.at4 i) (w.at4 i) := by
  fin_cases i <;> rfl

end Block

abbrev Z := ℤ × ℤ
abbrev Row := Block ℤ
abbrev Columns := Block Z

def real (p : Z) : Point := (p.1,p.2)
def row (v : Row) : Flux := fun i => (v.at4 i : ℝ)
def det (p q : Z) : ℤ := p.1*q.2-p.2*q.1

theorem real_det (p q : Z) : (det p q : ℝ) = cross (real p) (real q) := by
  simp [det,real,cross]

def applyZ (v : Columns) (q : Row) : Z :=
  (q.a*v.a.1+q.b*v.b.1+q.c*v.c.1+q.d*v.d.1,
   q.a*v.a.2+q.b*v.b.2+q.c*v.c.2+q.d*v.d.2)

structure Data where
  V : Columns
  x : Row
  y : Row

namespace Data

def asTable (s : Data) : Table := ⟨real ∘ s.V.at4,row s.x,row s.y⟩

def Q (s : Data) (q : Row) : ℤ :=
  det (applyZ s.V (q.zip (· * ·) s.x)) (applyZ s.V (q.zip (· * ·) s.y))

theorem act_eq (s : Data) (q : Row) : s.asTable.act (row q) = real (applyZ s.V q) := by
  change ∑ i, (row q i) • real (s.V.at4 i) = _
  rw [Fin.sum_univ_four]
  ext <;> simp [row,Block.at4,real,applyZ]

theorem mul_row (q r : Row) : row (q.zip (· * ·) r) = row q * row r := by
  funext i
  simp [row,Block.zip_at]

theorem add_row (q r : Row) : row (q.zip (· + ·) r) = row q + row r := by
  funext i
  simp [row,Block.zip_at]

theorem Q_eq (s : Data) (q : Row) : (s.Q q : ℝ) = s.asTable.Q (row q) := by
  rw [Q,real_det,← act_eq s,← act_eq s,mul_row,mul_row]
  rfl

end Data

end Census
end PositiveCycles
