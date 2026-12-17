/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.RadialCollar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No interior point beyond a boundary point on the same ray -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Collar TwoMolecules

variable {f : Field} {C : Orbit} {p z v : Point}

/-- A ray cannot have a boundary point followed by an interior point. -/
theorem radial_gap (hc : PeriodicOrbit f C) (hp : Surrounds f C p)
    (hv : v ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : p + a • v ∈ C) (hi : Inside C (p + b • v)) : False := by
  obtain ⟨s, hs, hy, hl⟩ := before hc.compact hi hv
  have hle : a ≤ b+s := by
    by_contra! he
    have hh := (hl (a-b) ⟨by linarith, by linarith⟩).1
    rw [add_assoc, ← add_smul, show b + (a-b) = a by ring] at hh
    exact hh hx
  have hpos := ha.trans_le hle
  rw [add_assoc, ← add_smul] at hy
  obtain ⟨r, hr, h₀, h₁⟩ := ((small_outward hc hp).and (eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds (div_pos (neg_pos.mpr hs) hpos)).filter_mono nhdsWithin_le_nhds))).exists
  have hr' : 0 < r := h₀
  have hi' := hl (s + r*(b+s)) ⟨lt_add_of_pos_right _ (mul_pos hr' hpos),
    by linarith [(lt_div_iff₀ hpos).mp h₁]⟩
  apply hr _ hy
  rw [add_sub_cancel_left, smul_smul, add_assoc, ← add_smul]
  rwa [add_assoc, ← add_smul, ← add_assoc b] at hi'

theorem radial_gap_hits (hc : PeriodicOrbit f C) (hp : Surrounds f C p)
    (hv : v ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : p + a • v ∈ C) (hy : p + b • v ∈ C) : False := by
  have hb := ha.trans hab
  obtain ⟨r, hr, h₁⟩ := ((small_inward hc hp).and
    ((eventually_lt_nhds (div_pos (sub_pos.mpr hab) hb)).filter_mono nhdsWithin_le_nhds)).exists
  have hi := hr _ hy
  rw [sub_add_cancel_left, smul_neg, smul_smul, add_assoc, ← sub_eq_add_neg, ← sub_smul] at hi
  exact radial_gap hc hp hv ha (by linarith [(lt_div_iff₀ hb).mp h₁]) hx hi

end Coverage
end PositiveCycles
