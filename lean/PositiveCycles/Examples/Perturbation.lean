/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.OrbitInputs

/-! # Eight fixed arrows with freely varying positive rates -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Filter Set Topology

abbrev Rates := Fin 8 → ℝ

def networkAt (r : Rates) : Network :=
  [⟨0,0,0,1,r 0⟩, ⟨1,0,0,0,r 1⟩, ⟨0,1,1,0,r 2⟩, ⟨1,1,0,0,r 3⟩,
   ⟨2,0,3,0,r 4⟩, ⟨2,0,2,1,r 5⟩, ⟨0,2,1,2,r 6⟩, ⟨0,2,0,3,r 7⟩]

def ratesAt (k : ℝ) : Rates :=
  ![C k/B k,k,B k,2*k*B k,k^2,U k/B k,(B k)^2,(k+6)*B k]

def TwoNests (F : Field) : Prop :=
  ∃ (S T : Orbit) (x y : Point), S ≠ T ∧ x ≠ y ∧
    PositiveCycle F S ∧ PositiveCycle F T ∧ Repelling F S ∧ Attracting F T ∧
    Surrounds F S x ∧ Surrounds F T y ∧ F.det x ≠ 0 ∧ F.det y ≠ 0 ∧
    Disjoint {u | Inside S u} {u | Inside T u}

end PositiveCycles.Examples
