/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.OrbitFacts
public import PositiveCycles.Examples.Multiplier
public import PositiveCycles.Cherkas.Clock

/-! # Affine fields, scalar multiples and the period mean -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coprime

def Affine (f : Field) :=
  (f.P.xx = 0 ∧ f.P.xy = 0 ∧ f.P.yy = 0) ∧
  (f.Q.xx = 0 ∧ f.Q.xy = 0 ∧ f.Q.yy = 0)

def mean (γ : ℝ → Point) (T : ℝ) : Point :=
  ((∫ t in (0:ℝ)..T, (γ t).1)/T,(∫ t in (0:ℝ)..T, (γ t).2)/T)

def dilate (p : Point) (a : ℝ) (z : Point) := p + a • (z-p)

def Scaled (f g : Field) (w : Point → ℝ) :=
  Continuous w ∧ ∀ z, f.eval z = w z • g.eval z

def FixedSign (w : Point → ℝ) (S : Orbit) :=
  (∀ z ∈ S, 0 < w z) ∨ (∀ z ∈ S, w z < 0)

end Coprime
end PositiveCycles
