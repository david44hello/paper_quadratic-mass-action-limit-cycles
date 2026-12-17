/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ExampleLinks.Network
public import PositiveCycles.Algebra
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card

/-! # Four distinct sources and dynamic equivalence of planar mass-action fields -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

open Examples

abbrev Site := Fin 6
abbrev Complex := ℕ × ℕ

def source : Site → Complex := ![(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
def swap : Site → Site := ![0,2,1,5,4,3]

/-- An unchanged entry is an empty slot. Each occupied slot contributes
one nonzero reaction. The order of the slots has no dynamical role. -/
abbrev Diagram := Site → Complex

def active (d : Diagram) : Finset Site := Finset.univ.filter fun i => d i ≠ source i

def Valid (d : Diagram) := (active d).card = 4 ∧ ∀ i, (d i).1 + (d i).2 ≤ 3

def delta (i : Site) (p : Complex) : Point :=
  ((p.1:ℝ) - (source i).1,(p.2:ℝ) - (source i).2)

def column (d : Diagram) (i : Site) : Point := delta i (d i)

def RankTwo (d : Diagram) := ∃ i j, cross (column d i) (column d j) ≠ 0

def Kernel (d : Diagram) :=
  ∃ k : Site → ℝ, (∀ i, 0 < k i) ∧ ∑ i, k i • column d i = 0

def Eligible (d : Diagram) := Valid d ∧ RankTwo d ∧ Kernel d

def coeffAt (f : Field) (i : Site) : Point := (f.P.coeffs i,f.Q.coeffs i)

/-- Each active source has its own arbitrary strictly positive rate.
An empty slot contributes zero at every rate. -/
def Family (d : Diagram) : Set Field :=
  {f | ∃ k : Site → ℝ, (∀ i, 0 < k i) ∧ ∀ i, coeffAt f i = k i • column d i}

/-- The orbit of an entire family under simultaneous exchange of inputs
and outputs. A fixed family gives a singleton. -/
def Class (d : Diagram) : Set (Set Field) := {Family d, Field.exchange '' Family d}

def exchange (d : Diagram) : Diagram := fun i => (d (swap i)).swap

def Rays (d e : Diagram) := ∀ i, ∃ k : ℝ, 0 < k ∧ column e i = k • column d i

def Population := Class '' {d | Eligible d}
def Fields (c : Set (Set Field)) := ⋃₀ c
def PosEq (f : Field) (z : Point) := Positive z ∧ Equilibrium f z
def Regular (c : Set (Set Field)) := ∃ f ∈ Fields c, ∃ z, PosEq f z ∧ f.det z ≠ 0
def Singular (c : Set (Set Field)) := ∃ f ∈ Fields c, ∃ z, PosEq f z ∧ f.det z = 0

/-- Agreement of a reaction list and a diagram after forgetting rates.
Every source occurs once at most, with no extra or missing reactions. -/
def Represents (d : Diagram) (N : Network) : Prop :=
  (N.map (fun a => (a.i,a.j))).Nodup ∧
  (∀ a ∈ N, 0 < a.rate ∧ ∃ i ∈ active d, (a.i,a.j) = source i ∧ (a.k,a.l) = d i) ∧
  ∀ i ∈ active d, ∃ a ∈ N, (a.i,a.j) = source i

def Networks (N : Network) : Prop :=
  Admissible N ∧ SmallProducts N ∧ DistinctSteps N ∧ N.length = 4 ∧
  (N.map (fun a => (a.i,a.j))).Nodup

end Census
end PositiveCycles
