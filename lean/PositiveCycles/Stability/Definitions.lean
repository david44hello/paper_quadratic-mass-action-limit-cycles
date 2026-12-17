/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.NearbyReturn
public import PositiveCycles.TimeCorrection
public import PositiveCycles.Examples.Stationary
public import PositiveCycles.Examples.TimeReverse

/-! # First returns and orbital stability in a specified time direction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Stability

open Section LocalFlow Examples

def FirstReturn (f : Field) (C : Orbit) (P : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ γ T, PeriodicSolution f γ T ∧ range γ = C ∧
    (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧ (f.eval (γ 0)).2 < 0 ∧
    d = Real.exp (logMultiplier f γ T) ∧ P 0 = 0 ∧ HasDerivAt P d 0 ∧
    HasDerivAt (fun s => P s - s) (d-1) 0 ∧ d-1 ≠ 0 ∧
    ∃ R > 0, ∀ᶠ s in 𝓝 (0 : ℝ), ReturnsIn f (γ 0) R s (P s - s) univ

def Basin (f : Field) (C : Orbit) : Prop :=
  (∀ U : Set Point, IsOpen U → C ⊆ U → ∃ V : Set Point, IsOpen V ∧ C ⊆ V ∧
    ∀ y ∈ V, ∀ t ≥ 0, ExistsAt f y t ∧ flow f y t ∈ U) ∧
  ∃ V : Set Point, IsOpen V ∧ C ⊆ V ∧ ∀ y ∈ V, ∀ U : Set Point,
    IsOpen U → C ⊆ U → ∀ᶠ t in atTop, ExistsAt f y t ∧ flow f y t ∈ U

end Stability
end PositiveCycles
