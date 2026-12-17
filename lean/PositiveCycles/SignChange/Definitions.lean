/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SignChange.Between
public import PositiveCycles.Coverage.InteriorTurn
public import PositiveCycles.ReturnTheorem

/-! # Realization and confinement for a fixed short transversal -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace SignChange

open Coverage

variable {f : Field} {p q : Point} {C U : Orbit}

def Realizes (W : ReturnWindow f C p U) (g : Field) (V : Orbit) (s : ℝ) (A : Orbit) : Prop :=
  LimitCycle g A ∧ A ⊆ V ∧ Inside A p ∧
    (∀ t ∈ Ioo (-W.r) W.r, SectionPoint W.x W.v t ∈ A ↔ t = s) ∧
    ∃ q γ T, Surrounds g A q ∧ Oriented g A q γ T ∧
      OneTurn (fun t => Slices.plane (γ t - p)) T

def Controlled (W : ReturnWindow f C p U) : Prop :=
  (∀ s ∈ Icc (-W.r) W.r, W.D f s = 0 ↔ s = 0) ∧
  ∀ V : Orbit, IsOpen V → C ⊆ V → ∀ᶠ y : Field × ℝ in 𝓝 (f,0),
    IsolatedZero (W.D y.1) y.2 → ∃ A, Realizes W y.1 V y.2 A

def Returns (W : ReturnWindow f C p U) (g : Field) (r : ℝ) : Prop :=
  AnalyticOnNhd ℝ (W.D g) (Icc (-r) r) ∧
  ∀ s ∈ Icc (-r) r, FirstReturn g W.x W.v W.R s (W.D g s)

end SignChange
end PositiveCycles
