/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TransverseRoots
public import PositiveCycles.Approximation

/-! # An inward affine chart cannot place both classical foci in the open quadrant -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

theorem obstruction {a : Data} (ha : Family a) (g : Field) (L : Point ≃ₗ[ℝ] Point)
    (w : Point) (s : ℝ) (hc : Inward a.field g L w s) :
    ¬ (Positive (w + L 0) ∧ Positive (w + L (0,1))) := by
  classical
  rintro ⟨hp, hq⟩
  obtain ⟨-, d₀, d₁, he⟩ := classical_roots a ha
  have hp' := hc.equilibrium ((he 0).mpr (Or.inl rfl))
  have hq' := hc.equilibrium ((he (0,1)).mpr (Or.inr rfl))
  have dp : 0 < g.det (w+L 0) := by rw [hc.det_eq, d₀]; exact one_pos
  have dq : 0 < g.det (w+L (0,1)) := by rw [hc.det_eq, d₁]; exact sub_pos.mpr ha.parameters.1
  have hn : w + L 0 ≠ w + L (0,1) := fun h =>
    (show (0 : Point) ≠ (0,1) by simp [Prod.ext_iff]) (L.injective (add_left_cancel h))
  have hnear := approximate_positive_det hc.1 hp hq hn hp' hq' dp dq
  have hh := local_signs ha
  rw [← pull_inward hc] at hh
  obtain ⟨G, ⟨⟨⟨E, hE, heq⟩, _⟩, h₀, h₁⟩, hy, hden, hdisc⟩ :=
    ((mem_closure_iff_frequently.mp hnear).and_eventually
      ((pull_continuous L w s).continuousAt.eventually hh)).exists
  have hle : E ⊆ {w + L 0, w + L (0,1)} := by
    intro z hz
    let v := L.symm (z-w)
    have hv : w+L v = z := by simp [v]
    have hv' : Equilibrium G (w+L v) := by rw [hv]; exact (heq z).mpr hz
    have hpair := only_pair (pull_zero L w s h₀) (pull_zero L w s h₁)
      hy hden hdisc v (pull_zero L w s hv')
    rw [← hv]
    rcases hpair with he' | he' <;> simp [he']
  have hcard := Finset.card_le_card hle
  simp [hE] at hcard

end Charts
end PositiveCycles
