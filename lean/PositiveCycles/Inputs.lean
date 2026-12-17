/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
public import Mathlib.Analysis.Analytic.Basic

/-! # Classical distribution, planar separation and local return maps -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

def cross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

def Quad.pencil (p q : Quad) (t : ℝ) : Quad :=
  ⟨p.c + t*q.c, p.x + t*q.x, p.y + t*q.y, p.xx + t*q.xx, p.xy + t*q.xy, p.yy + t*q.yy⟩

def pencil (f h : Field) (t : ℝ) : Field := ⟨f.P.pencil h.P t, f.Q.pencil h.Q t⟩

def Occupied (f : Field) (p : Point) : Prop := (Nest f p).Nonempty

/-- Plane-wide quadratic distribution facts from the refereed paper by A. Zegeling, Nests of
limit cycles in quadratic systems, Section 1 and Theorems 1.2 and 5.4. -/
structure QuadraticTheory : Prop where
  unique : ∀ f C, LimitCycle f C → ∃! p, Surrounds f C p
  focus : ∀ f p, Occupied f p → f.trace p ^ 2 < 4 * f.det p
  atMostTwo : ∀ f p q w, Occupied f p → Occupied f q → Occupied f w →
    p ≠ q → w = p ∨ w = q
  distribution : ∀ f p q, p ≠ q → (Nest f p).Subsingleton ∨ (Nest f q).Subsingleton
  four : ∀ f p q, FourReal f → p ≠ q → Occupied f p → Occupied f q → (Nest f p).Subsingleton

/-- Affine functions used to cut a planar Jordan curve. -/
structure Line where
  a : ℝ
  b : ℝ
  c : ℝ

def Line.linear (l : Line) (z : Point) := l.a*z.1 + l.b*z.2
def Line.eval (l : Line) (z : Point) := l.linear z + l.c
def Line.proper (l : Line) := l.a ≠ 0 ∨ l.b ≠ 0

/-- A transverse cut through a closed orbit has an interior chord whose
two boundary crossings have opposite directions. -/
def JordanSlices : Prop :=
  ∀ (f : Field) (C : Orbit) (p : Point) (l : Line),
    LimitCycle f C → Inside C p → l.proper → 0 < l.eval p →
    (∃ z ∈ C, l.eval z ≤ 0) →
    (∀ z ∈ C, l.eval z = 0 → l.linear (f.eval z) ≠ 0) →
    ∃ x ∈ C, ∃ y ∈ C, l.eval x = 0 ∧ l.eval y = 0 ∧
      l.linear (f.eval x) < 0 ∧ 0 < l.linear (f.eval y) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, Inside C ((1-t) • x + t • y)

def SectionPoint (x v : Point) (s : ℝ) := x + s • v

/-- A first positive return to the open segment of half-length parameter R. -/
def FirstReturn (g : Field) (x v : Point) (R s d : ℝ) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → Point), 0 < T ∧ γ 0 = SectionPoint x v s ∧
    γ T = SectionPoint x v (s + d) ∧ |s + d| < R ∧
    (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt γ (g.eval (γ t)) t) ∧
    ∀ t ∈ Ioo (0 : ℝ) T, ∀ r ∈ Ioo (-R) R, γ t ≠ SectionPoint x v r

def IsolatedZero (D : ℝ → ℝ) (s : ℝ) : Prop := D s = 0 ∧ ∀ᶠ t in 𝓝[≠] s, D t ≠ 0

/-- A nonnegative infinitesimal rotation with a strict point on the orbit. -/
def Rotates (f h : Field) (C : Orbit) : Prop :=
  (∀ z ∈ C, 0 ≤ cross (f.eval z) (h.eval z)) ∧ ∃ z ∈ C, 0 < cross (f.eval z) (h.eval z)

/-- Local Poincaré section data, oriented so a positive infinitesimal
rotation gives positive displacement at the old fixed point. -/
structure ReturnWindow (f : Field) (C : Orbit) (p : Point) (U : Set Point) where
  x : Point
  v : Point
  R : ℝ
  r : ℝ
  D : Field → ℝ → ℝ
  onCycle : x ∈ C
  transverse : 0 < cross (f.eval x) v
  small : 0 < r ∧ r < R
  fixed : D f 0 = 0
  endpoints : D f (-r) ≠ 0 ∧ D f r ≠ 0
  continuous : ∀ᶠ g in 𝓝 f, ∀ s ∈ Icc (-r) r, ContinuousAt (fun k => D k s) g
  returns : ∀ᶠ g in 𝓝 f, AnalyticOnNhd ℝ (D g) (Icc (-r) r) ∧
    (∀ s ∈ Icc (-r) r, FirstReturn g x v R s (D g s)) ∧
    (Equilibrium g p → ∀ s ∈ Ioo (-r) r, IsolatedZero (D g) s →
      ∃ A ∈ Nest g p, A ⊆ U ∧ ∀ t ∈ Ioo (-r) r, SectionPoint x v t ∈ A ↔ t = s)
  variation : ∀ h, Rotates f h C →
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (fun t => D (pencil f h t) 0) a 0

/-- The analytic return-map theorem and its variational sign criterion.
All nearby fields are in the unrestricted quadratic coefficient space. -/
def ReturnTheory : Prop :=
  ∀ (f : Field) (C : Orbit) (p : Point) (U : Set Point), C ∈ Nest f p →
    IsOpen U → C ⊆ U → Nonempty (ReturnWindow f C p U)

end PositiveCycles
