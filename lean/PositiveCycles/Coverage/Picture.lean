/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.NearbyIndices

/-! # The index argument for four nearby real equilibria

The original contours stay fixed. For every sufficiently close generic
field with a strict margin, every sufficiently large coordinate triangle
gives the same argument. The size threshold may depend on the field.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {f : Field} {C D : Orbit}

theorem picture_near (hc : PositiveCycle f C) (hd : PositiveCycle f D)
    (hdis : Disjoint {p | Inside C p} {p | Inside D p}) :
    ∀ᶠ k in 𝓝 f, Generic k → (∃ ε > (0:ℝ), Margin k ε) →
      FourSimple k ∧ ∀ᶠ R in atTop, IndexPicture k C D R := by
  filter_upwards [unit_near hc.1.1, unit_near hd.1.1] with k hkC hkD
  rintro hk ⟨ε,hε,hm⟩
  obtain ⟨hf, hp⟩ := hm.faces hε
  have hall : ∀ᶠ R in atTop, FourSimple k ∧ IndexPicture k C D R := by
    filter_upwards [eventually_gt_atTop (0:ℝ), contains_eventually hc,
      contains_eventually hd, bounded_zeros hk.finite] with R hr hC hD hb
    exact picture_at hk hf hkC hkD hdis hr hC hD
      (fun p he hx hy => ⟨hp _ he hx hy, hb _ he⟩)
  obtain ⟨_,hfour,_⟩ := hall.exists
  exact ⟨hfour, hall.mono (fun _ h => h.2)⟩

theorem picture_sequence (hf : Faces f) (hc : PositiveCycle f C) (hd : PositiveCycle f D)
    (hdis : Disjoint {p | Inside C p} {p | Inside D p}) :
    ∃ (ε : ℕ → ℝ) (g : ℕ → Field), Tendsto ε atTop (𝓝[>] 0) ∧
      Tendsto g atTop (𝓝 f) ∧ (∀ j, 0 < ε j ∧ Margin (g j) (ε j) ∧ Generic (g j)) ∧
      ∀ᶠ j in atTop, FourSimple (g j) ∧ ∀ᶠ R in atTop, IndexPicture (g j) C D R := by
  obtain ⟨ε,g,he,hg,h⟩ := generic_sequence hf
  refine ⟨ε,g,he,hg,h,?_⟩
  filter_upwards [hg.eventually (picture_near hc hd hdis)] with j hj
  exact hj (h j).2.2 ⟨ε j,(h j).1,(h j).2.1⟩

end Coverage
end PositiveCycles
