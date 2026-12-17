/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Shifted.Interval

/-! # Persistence after fixing a perturbation that splits a semistable cycle -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Shifted

open SignChange
variable {f : Field} {p : Point} {C U : Orbit} {W : ReturnWindow f C p U}

theorem uniform (hw : Controlled W) :
    ∃ δ ∈ Ioo (0:ℝ) W.r, ∀ᶠ g in 𝓝 f, ∀ s ∈ Ioo (-δ) δ, Changes (W.D g) s →
      ∀ A, Realizes W g univ s A → PersistsAt W g s A := by
  obtain ⟨δ,hδ,hh⟩ := rectangle hw
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with g hg
  exact fun s hs hz _ ha => (hg s hs).persist hz ha

theorem shifted (hw : Controlled W) :
    ∀ᶠ g in 𝓝 f, ∃ δ > (0:ℝ), ∀ s ∈ Ioo (-δ) δ, Changes (W.D g) s →
      ∀ A, Realizes W g univ s A → PersistsAt W g s A := by
  obtain ⟨δ,hδ,hh⟩ := uniform hw
  exact hh.mono fun _ h => ⟨δ,hδ.1,h⟩

end Shifted
end PositiveCycles
