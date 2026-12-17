/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Verify

/-! # Finding and verifying extreme rays by signed minors -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

def orient (v : Row) : Row :=
  if allB (v.map fun x => decide (0 ≤ x)) then v
  else if allB (v.map fun x => decide (x ≤ 0)) then v.map Neg.neg
  else ⟨0,0,0,0⟩

/-- The three minors of any triple give a relation. The search only
proposes a pair. The verifier checks its two relations from scratch. -/
def candidates (v : Columns) : Block Row :=
  let ab := det v.a v.b
  let ac := det v.a v.c
  let ad := det v.a v.d
  let bc := det v.b v.c
  let bd := det v.b v.d
  let cd := det v.c v.d
  ⟨orient ⟨0,cd,-bd,bc⟩,orient ⟨cd,0,-ad,ac⟩,orient ⟨bd,-ad,0,ab⟩,orient ⟨bc,-ac,ab,0⟩⟩

def choosePair (c : Block Row) : Row × Row :=
  if spans c.a c.b then (c.a,c.b)
  else if spans c.a c.c then (c.a,c.c)
  else if spans c.a c.d then (c.a,c.d)
  else if spans c.b c.c then (c.b,c.c)
  else if spans c.b c.d then (c.b,c.d)
  else (c.c,c.d)

def test (s : Data) : Label :=
  if reject s.V then .reject
  else
    let p := choosePair (candidates s.V)
    check s p.1 p.2

theorem test_sound (s : Data) (h : test s ≠ .error) : s.asTable.Result (test s) := by
  unfold test at *
  split
  · rename_i hr
    exact reject_correct hr
  rename_i hn
  rw [ite_eq_right hn] at h
  exact check_sound h

end Census
end PositiveCycles
