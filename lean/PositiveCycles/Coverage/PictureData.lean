/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.LargeTriangle
public import PositiveCycles.Coverage.OldSum
public import PositiveCycles.Coverage.Circle
public import PositiveCycles.Coverage.Inflate
public import PositiveCycles.Generic

/-! # Index data for two fixed contours in a sufficiently large triangle

The four real zeros include a negative-index point strictly outside
both contours in the open quadrant. The fourth point need not be in the
quadrant. Each contour surrounds a unique zero of index one.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open scoped Classical
open Triangle

def Margin (k : Field) (ε : ℝ) :=
  ∀ s : ℝ, 0 ≤ s →
    ε/2*(1+s^2) ≤ k.P.eval (0,s) ∧ ε/2*(1+s^2) ≤ k.Q.eval (s,0)

def Contains (R : ℝ) (C : Orbit) :=
  ∀ p, p ∈ C ∨ Inside C p → triangleInterior R p

def OneInside (k : Field) (C : Orbit) :=
  ∃ p, Surrounds k C p ∧ LocalIndex k p 1 ∧ ∀ q, Surrounds k C q → q = p

def IndexPicture (k : Field) (C D : Orbit) (R : ℝ) :=
  0 < R ∧ Regular k R ∧ Contains R C ∧ Contains R D ∧
  (∀ p, Equilibrium k p → 0 ≤ p.1 → 0 ≤ p.2 → triangleInterior R p) ∧
  ∃ (E : Finset Point) (n : ℤ), (∀ z, Equilibrium k z ↔ z ∈ E) ∧ E.card = 4 ∧
    (∀ z ∈ E, k.det z ≠ 0 ∧ LocalIndex k z (Real.sign (k.det z))) ∧
    Winds k R n ∧ n ≤ 1 ∧
    (∑ p ∈ E.filter (triangleInterior R), Real.sign (k.det p)) = (n:ℝ) ∧
    (∑ p ∈ E.filter (Inside C), Real.sign (k.det p)) = 1 ∧
    (∑ p ∈ E.filter (Inside D), Real.sign (k.det p)) = 1 ∧
    (∑ p ∈ E.filter (fun p => triangleInterior R p ∧ ¬Inside C p ∧ ¬Inside D p),
      Real.sign (k.det p)) ≤ -1 ∧
    (∃ p ∈ E, triangleInterior R p ∧ ¬Inside C p ∧ ¬Inside D p ∧
      p ∉ C ∧ p ∉ D ∧ k.det p < 0 ∧ LocalIndex k p (-1)) ∧
    (E.filter (Inside C)).card = 1 ∧ (E.filter (Inside D)).card = 1 ∧
    OneInside k C ∧ OneInside k D

end Coverage
end PositiveCycles
