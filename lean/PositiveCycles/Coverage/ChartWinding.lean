/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.ChartIndex
public import PositiveCycles.Coverage.LargeTriangle
public import PositiveCycles.Winding
import Mathlib.Tactic.NormNum

/-! # Obstruction from the winding number of the original chart

A field with exactly two zeros of positive determinant in the open
quadrant has winding number two on every sufficiently large coordinate
triangle. Weak inward signs on the axes would bound it by one.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace ClassicalChart

open Charts

variable {a : Data} {f g : Field} {L : Charts.Change} {w : Point} {s : ℝ}

open scoped Classical

theorem large_winding {p q : Point} (hn : p ≠ q) (hp : Positive p) (hq : Positive q)
    (he : ∀ z, Equilibrium g z ↔ z = p ∨ z = q) (h₁ : 0 < g.det p) (h₂ : 0 < g.det q) :
    ∀ᶠ R in atTop, Triangle.Regular g R ∧ Triangle.Winds g R 2 := by
  let E : Finset Point := {p,q}
  have hE (z) : Equilibrium g z ↔ z ∈ E := by simp [he,E]
  have hs (z) (hz : z ∈ E) : g.det z ≠ 0 := by
    rcases (he z).mp ((hE z).mpr hz) with rfl | rfl
    · exact h₁.ne'
    · exact h₂.ne'
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (p.1+p.2),
    eventually_gt_atTop (q.1+q.2)] with R hr hpr hqr
  have hpi : triangleInterior R p := ⟨hp,hpr⟩
  have hqi : triangleInterior R q := ⟨hq,hqr⟩
  have hreg : Triangle.Regular g R := by
    apply edge_regular hr
    intro z hz _ _
    rcases (he z).mp hz with rfl | rfl
    · exact hpi
    · exact hqi
  obtain ⟨n,hw,_⟩ := Triangle.winds_unique g R hreg
  have hi := triangle_sum hE hs hr hreg hw
  have htwo : (n:ℝ) = 2 := by
    norm_num [E,hn,hpi,hqi,Real.sign_of_pos h₁,Real.sign_of_pos h₂] at hi
    exact_mod_cast hi
  have heq : n = 2 := by exact_mod_cast htwo
  exact ⟨hreg,heq ▸ hw⟩

theorem by_index (ha : Family a) (hc : Inward a.field g L w s) :
    ¬ (Positive (w + L 0) ∧ Positive (w + L (0,1))) := by
  rintro ⟨hp,hq⟩
  obtain ⟨_,d₀,d₁,he⟩ := classical_roots a ha
  have hn : w + L 0 ≠ w + L (0,1) := fun h =>
    (show (0 : Point) ≠ (0,1) by simp [Prod.ext_iff]) (L.injective (add_left_cancel h))
  have eq (y) : Equilibrium g y ↔ y = w + L 0 ∨ y = w + L (0,1) := by
    obtain ⟨z,rfl⟩ : ∃ z, w+L z = y := ⟨L.symm (y-w),by simp⟩
    have h : Equilibrium g (w+L z) ↔ Equilibrium a.field z := by
      rw [Equilibrium,hc.2.2]
      rcases hc.2.1 with hs | hs <;> simp [hs,Equilibrium]
    simp only [h,he,add_right_inj,L.injective.eq_iff]
  have h₁ : 0 < g.det (w+L 0) := by rw [hc.det_eq,d₀]; exact zero_lt_one
  have h₂ : 0 < g.det (w+L (0,1)) := by rw [hc.det_eq,d₁]; exact sub_pos.mpr ha.parameters.1
  obtain ⟨R,⟨_,hw⟩,hr⟩ := ((large_winding hn hp hq eq h₁ h₂).and
    (eventually_gt_atTop (0:ℝ))).exists
  exact (by decide : ¬(2:ℤ) ≤ 1) (hw.le_one hr hc.1)

end ClassicalChart

end Coverage
end PositiveCycles
