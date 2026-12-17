/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.ENat.Lattice

/-! # Positive limit cycles of planar quadratic fields

For a planar quadratic field with weak inward signs on the axes, if
two distinct nests each contain a positive limit cycle, each contains
exactly one positive limit cycle. For two-species mass action with at
most two molecules per reactant, three positive cycles imply that all
positive cycles surround a single equilibrium. The supremum is at
least four exactly when some nest contains at least four such cycles.

The examples specify the eleven rational reactions and the algebraic
eight-reaction change of coordinates. Each field has exactly two
limit cycles in the whole plane. Both are positive. The signs of the
divergence integrals indicate whether the nontrivial Floquet multipliers
are above or below one.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

abbrev Point := ℝ × ℝ
abbrev Orbit := Set Point

/-- Coefficients in the order 1, x, y, x², xy, y². -/
structure Quad where
  c : ℝ
  x : ℝ
  y : ℝ
  xx : ℝ
  xy : ℝ
  yy : ℝ

def Quad.eval (q : Quad) (z : Point) : ℝ :=
  q.c + q.x * z.1 + q.y * z.2 + q.xx * z.1 ^ 2 + q.xy * z.1 * z.2 + q.yy * z.2 ^ 2

section
-- Keep the two uses of 2 here independent of the examples, as in the
-- separate source modules. Give the usual numeral proof its original name.
local instance (priority := high) Quad.dx._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

def Quad.dx (q : Quad) (z : Point) : ℝ := q.x + 2 * q.xx * z.1 + q.xy * z.2
def Quad.dy (q : Quad) (z : Point) : ℝ := q.y + q.xy * z.1 + 2 * q.yy * z.2

end

structure Field where
  P : Quad
  Q : Quad

def Field.eval (f : Field) (z : Point) : Point := (f.P.eval z, f.Q.eval z)

def Field.trace (f : Field) (z : Point) : ℝ := f.P.dx z + f.Q.dy z
def Field.det (f : Field) (z : Point) : ℝ :=
  f.P.dx z * f.Q.dy z - f.P.dy z * f.Q.dx z

def Positive (z : Point) : Prop := 0 < z.1 ∧ 0 < z.2

def Faces (f : Field) : Prop :=
  (∀ y : ℝ, 0 ≤ y → 0 ≤ f.P.eval (0, y)) ∧
  (∀ x : ℝ, 0 ≤ x → 0 ≤ f.Q.eval (x, 0))

def Equilibrium (f : Field) (z : Point) : Prop := f.eval z = 0

section
-- Use the same product instance as the definition with the smaller import list.
attribute [-instance] IsModuleTopology.toContinuousSMul InnerProductSpace.toNormedSpace

/-- A nonconstant periodic solution of the autonomous differential equation. -/
def PeriodicSolution (f : Field) (γ : ℝ → Point) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ (∀ t, HasDerivAt γ (f.eval (γ t)) t) ∧
    ∃ s t, γ s ≠ γ t

end

/-- Count images. Reparametrizations and multiple traversals give the same set. -/
def PeriodicOrbit (f : Field) (C : Orbit) : Prop :=
  ∃ (γ : ℝ → Point) (T : ℝ), PeriodicSolution f γ T ∧ range γ = C

/-- Isolation among periodic orbits in an open neighborhood of the image. -/
def LimitCycle (f : Field) (C : Orbit) : Prop :=
  PeriodicOrbit f C ∧ ∃ U : Set Point, IsOpen U ∧ C ⊆ U ∧
    ∀ D : Orbit, PeriodicOrbit f D → D ⊆ U → D = C

def PositiveCycle (f : Field) (C : Orbit) : Prop := LimitCycle f C ∧ ∀ z ∈ C, Positive z

/-- A point off the orbit in a bounded connected component of its complement. -/
def Inside (C : Orbit) (q : Point) : Prop :=
  q ∉ C ∧ ∃ R : ℝ, ∀ z ∈ connectedComponentIn Cᶜ q, ‖z‖ ≤ R

def Surrounds (f : Field) (C : Orbit) (q : Point) : Prop := Equilibrium f q ∧ Inside C q

def Nest (f : Field) (q : Point) : Set Orbit := {C | LimitCycle f C ∧ Surrounds f C q}
def PositiveNest (f : Field) (q : Point) : Set Orbit := {C | PositiveCycle f C ∧ Surrounds f C q}

def FourReal (f : Field) : Prop :=
  ∃ E : Finset Point, E.card = 4 ∧ ∀ z, Equilibrium f z ↔ z ∈ E

def FourSimple (f : Field) : Prop :=
  FourReal f ∧ ∀ z, Equilibrium f z → f.det z ≠ 0

/-- In the plane the nontrivial Floquet multiplier is the exponential of
this integral. We specify its sign relative to one by its logarithm. -/
def logMultiplier (f : Field) (γ : ℝ → Point) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, f.trace (γ t)

def Repelling (f : Field) (C : Orbit) : Prop :=
  LimitCycle f C ∧ ∃ γ T, PeriodicSolution f γ T ∧ range γ = C ∧ 0 < logMultiplier f γ T

def Attracting (f : Field) (C : Orbit) : Prop :=
  LimitCycle f C ∧ ∃ γ T, PeriodicSolution f γ T ∧ range γ = C ∧ logMultiplier f γ T < 0

namespace Examples

structure Reaction where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  rate : ℝ

abbrev Network := List Reaction

def Admissible (N : Network) : Prop :=
  ∀ a ∈ N, 0 < a.rate ∧ a.i + a.j ≤ 2

def SmallProducts (N : Network) : Prop := ∀ a ∈ N, a.k + a.l ≤ 3

def DistinctSteps (N : Network) : Prop :=
  (N.map (fun a => (a.i,a.j,a.k,a.l))).Nodup ∧ ∀ a ∈ N, (a.i,a.j) ≠ (a.k,a.l)

def RationalRates (N : Network) : Prop :=
  ∀ a ∈ N, ∃ q : ℚ, a.rate = q

def AlgebraicRates (N : Network) : Prop :=
  ∀ a ∈ N, IsAlgebraic ℚ a.rate

def Reaction.dx (a : Reaction) : ℝ := a.rate * ((a.k : ℝ) - a.i)
def Reaction.dy (a : Reaction) : ℝ := a.rate * ((a.l : ℝ) - a.j)

def coeff (N : Network) (D : Reaction → ℝ) (i j : ℕ) : ℝ :=
  (N.map (fun a => if a.i = i ∧ a.j = j then D a else 0)).sum

def collect (N : Network) (D : Reaction → ℝ) : Quad :=
  ⟨coeff N D 0 0, coeff N D 1 0, coeff N D 0 1,
   coeff N D 2 0, coeff N D 1 1, coeff N D 0 2⟩

def massAction (N : Network) : Field := ⟨collect N Reaction.dx, collect N Reaction.dy⟩

def μ : ℝ := 1/10^12
def R : ℝ := 1/2000000
def p : Point := (1,2)
def q : Point := (2,3)

def baseField : Field :=
  ⟨⟨0,-2,1,4,-4,1⟩,⟨10+3*μ,2+μ,-(10+3*μ),16-2*μ,-(20-2*μ),8⟩⟩

def eleven : Network :=
  [⟨1,0,0,0,2⟩, ⟨0,1,1,1,1⟩, ⟨2,0,3,0,4⟩, ⟨1,1,0,1,4⟩, ⟨0,2,1,2,1⟩,
   ⟨0,0,0,1,10+3*μ⟩, ⟨1,0,1,1,2+μ⟩, ⟨0,1,0,0,10+3*μ⟩,
   ⟨2,0,2,1,16-2*μ⟩, ⟨1,1,1,0,20-2*μ⟩, ⟨0,2,0,3,8⟩]

def reflect (z : Point) : Point := (3-z.1,5-z.2)
def toLocal (z : Point) : Point := (z.1-1,2*z.1-z.2)
def fromLocal (z : Point) : Point := (1+z.1,2+2*z.1-z.2)

def du (_u v : ℝ) : ℝ := -v + v^2
def dv (u v : ℝ) : ℝ := 2*u-8*u^2+12*u*v-6*v^2+μ*(u-v)*(1-2*u)
def rSq (u v : ℝ) : ℝ := u^2+v^2/2

def energy (u v : ℝ) : ℝ :=
  rSq u v + μ/2*(u^2-u*v) - 32/3*u^3 - 6*u*v^2 - 7/3*v^3 +
    24*u^4 + 12*u^3*v + 30*u*v^3 + 3/2*v^4

def AnnulusUV (u v : ℝ) : Prop :=
  μ/32 ≤ energy u v ∧ energy u v ≤ μ/16 ∧ rSq u v ≤ R^2

def Annulus (z : Point) : Prop := AnnulusUV (toLocal z).1 (toLocal z).2

def B (k : ℝ) : ℝ := k+6-(6+μ)/k
def A (k : ℝ) : ℝ := (12+3*μ-k-B k)/(12+2*μ)
def C (k : ℝ) : ℝ := (1-A k)*(10+3*μ-(8+2*μ)*A k)
def U (k : ℝ) : ℝ := 8+2*μ-(12+2*μ)*k+(6+k)*k^2
def H (k : ℝ) : ℝ := (16+4*μ)*A k-(18+5*μ)+k*B k

def chart (k : ℝ) (z : Point) : Point :=
  (z.1-A k,(k*(z.1-A k)-(2*z.1-z.2))/B k)

def chartInv (k : ℝ) (z : Point) : Point :=
  (z.1+A k,2*(z.1+A k)-k*z.1+B k*z.2)

def push (k : ℝ) (w : Point) : Point := (w.1,(w.2+(k-2)*w.1)/B k)

def eight (k : ℝ) : Network :=
  [⟨0,0,0,1,C k/B k⟩, ⟨1,0,0,0,k⟩, ⟨0,1,1,0,B k⟩, ⟨1,1,0,0,2*k*B k⟩,
   ⟨2,0,3,0,k^2⟩, ⟨2,0,2,1,U k/B k⟩, ⟨0,2,1,2,(B k)^2⟩, ⟨0,2,0,3,(k+6)*B k⟩]

def eightField (k : ℝ) : Field :=
  ⟨⟨0,-k,B k,k^2,-2*k*B k,(B k)^2⟩,⟨C k/B k,0,-B k,U k/B k,-2*k*B k,(k+6)*B k⟩⟩

structure ExactEleven : Prop where
  size : eleven.length = 11
  steps : DistinctSteps eleven
  admissible : Admissible eleven
  small : SmallProducts eleven
  rational : RationalRates eleven
  field : massAction eleven = baseField
  simple : FourSimple baseField
  fixed : Equilibrium baseField p ∧ Equilibrium baseField q ∧ p ≠ q
  determinant : baseField.det p = 2+μ ∧ baseField.det q = 2+μ
  traces : baseField.trace p = -μ ∧ baseField.trace q = μ
  symmetry : ∀ z, baseField.eval (reflect z) = baseField.eval z
  coordinates : ∀ u v, baseField.eval (fromLocal (u,v)) = (du u v,2*du u v-dv u v)

section
-- Match the product instance in the derivative field, as for PeriodicSolution.
attribute [-instance] IsModuleTopology.toContinuousSMul InnerProductSpace.toNormedSpace

structure ExactEight (k : ℝ) : Prop where
  parameter : 2 < k ∧ k < 3 ∧ H k = 0 ∧ IsAlgebraic ℚ k
  size : (eight k).length = 8
  steps : DistinctSteps (eight k)
  admissible : Admissible (eight k)
  small : SmallProducts (eight k)
  algebraic : AlgebraicRates (eight k)
  field : massAction (eight k) = eightField k
  left_inv : Function.LeftInverse (chartInv k) (chart k)
  right_inv : Function.RightInverse (chartInv k) (chart k)
  derivative : ∀ z w, HasDerivAt (fun t : ℝ => chart k (z + t • w)) (push k w) 0
  transport : ∀ z, (eightField k).eval (chart k z) = push k (baseField.eval z)
  positive : ∀ z, Annulus z → Positive (chart k z) ∧ Positive (chart k (reflect z))

end
end Examples

open Examples

def OneEach (f : Field) : Prop :=
  ∀ p q : Point, p ≠ q → (PositiveNest f p).Nonempty → (PositiveNest f q).Nonempty →
    (∃! C, C ∈ PositiveNest f p) ∧ (∃! C, C ∈ PositiveNest f q)

/-- Lower thresholds count distinct images even if the total is unbounded. -/
def AtLeast (n : ℕ) (S : Set Orbit) : Prop :=
  ∃ C : Fin n → Orbit, Function.Injective C ∧ ∀ i, C i ∈ S

def S₂ : ℕ∞ :=
  ⨆ n : ℕ, ⨆ (_ : ∃ N : Network, Admissible N ∧ AtLeast n {C | PositiveCycle (massAction N) C}),
    (n : ℕ∞)

/-- Theorem A. Weak axis inequalities suffice, including for
nonhyperbolic cycles and fields tangent to an entire axis. -/
theorem theorem_A_direct (f : Field) (hf : Faces f) : OneEach f := by
  sorry

/-- Corollary B. Three positive cycles force a common enclosed
equilibrium. The four-cycle threshold is equivalent to a witness
in a single nest. There is no product size restriction. -/
theorem corollary_B_full :
    (∀ N : Network, Admissible N → AtLeast 3 {C | PositiveCycle (massAction N) C} →
      ∃ p, Equilibrium (massAction N) p ∧
        ∀ C, PositiveCycle (massAction N) C → Inside C p) ∧
    (4 ≤ S₂ ↔ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p)) := by
  sorry

/-- Proposition C, eleven reactions. The rational network has two
positive hyperbolic cycles, repelling around (1,2) and attracting
around (2,3). They exhaust all limit cycles in the plane. -/
theorem eleven_full :
    ExactEleven ∧ ∃ S T : Orbit, S ≠ T ∧
      PositiveCycle (massAction eleven) S ∧ PositiveCycle (massAction eleven) T ∧
      Repelling (massAction eleven) S ∧ Attracting (massAction eleven) T ∧
      Surrounds (massAction eleven) S p ∧ Surrounds (massAction eleven) T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle (massAction eleven) D → D = S ∨ D = T := by
  sorry

namespace Examples

/-- Proposition C, eight reactions. An exact algebraic choice of the
chart parameter preserves both cycles, their stability types and
exhaustion in the plane. -/
theorem eight_cycles_direct :
    ∃ k : ℝ, ExactEight k ∧ ∃ S T : Orbit, S ≠ T ∧
      PositiveCycle (massAction (eight k)) S ∧ PositiveCycle (massAction (eight k)) T ∧
      Repelling (massAction (eight k)) S ∧ Attracting (massAction (eight k)) T ∧
      chart k p ≠ chart k q ∧ Surrounds (massAction (eight k)) S (chart k p) ∧
      Surrounds (massAction (eight k)) T (chart k q) ∧
      ∀ D : Orbit, LimitCycle (massAction (eight k)) D → D = S ∨ D = T := by
  sorry

end Examples
end PositiveCycles
