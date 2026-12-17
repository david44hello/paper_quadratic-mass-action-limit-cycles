/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TwoMolecules.Angular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Small radial displacements of a periodic orbit

Along a periodic orbit the radius vector is transverse. On a fixed line
the first intersection can be moved inward and the last one outward.
Connectedness gives the same conclusion simultaneously around the orbit.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Collar TwoMolecules

variable {f : Field} {C : Orbit} {p z v : Point}

theorem transverse_radius (hc : PeriodicOrbit f C) (hp : Surrounds f C p)
    (z : Point) (hz : z ∈ C) :
    cross (f.eval z) (p-z) ≠ 0 ∧ cross (f.eval z) (z-p) ≠ 0 := by
  have hn := right_ne_zero_of_mul (orbit_rotation hc hp hz).ne'
  have he : cross (f.eval z) (p-z) = cross (z-p) (f.eval z) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring
  have he' : cross (f.eval z) (z-p) = -cross (z-p) (f.eval z) := by
    unfold cross
    ring
  rw [he, he']
  exact ⟨hn, neg_ne_zero.mpr hn⟩

theorem small_inward (hc : PeriodicOrbit f C) (hp : Surrounds f C p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ C, Inside C (z + r • (p-z)) := by
  let v : Point := (1,0)
  obtain ⟨a, ha, hx, hl⟩ := before hc.compact hp.2 (show v ≠ 0 by simp [v])
  have hN : Continuous (fun z : Point => p-z) := continuous_const.sub continuous_id
  have hu := uniform hc hN (fun z hz => (transverse_radius hc hp z hz).1)
  filter_upwards [hu, self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with r hr (h₀ : 0 < r) h₁
  intro z hz
  refine side_constant hc hN hr hx hz ?_
  rw [sub_add_cancel_left, smul_neg, smul_smul, add_assoc, ← sub_eq_add_neg, ← sub_smul]
  exact hl _ ⟨by linarith [mul_neg_of_pos_of_neg h₀ ha],
    sub_nonpos.mpr (by nlinarith)⟩

theorem small_outward (hc : PeriodicOrbit f C) (hp : Surrounds f C p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ C, ¬ Inside C (z + r • (z-p)) := by
  obtain ⟨x, hx⟩ := hc.nonempty
  have hv : x-p ≠ 0 := sub_ne_zero.mpr (fun e => hp.2.1 (e ▸ hx))
  obtain ⟨a, ha, hy, hl⟩ := last_hit hc.compact (show p + (x-p) ∈ C by simpa) hv
  have hN : Continuous (fun z : Point => z-p) := continuous_id.sub continuous_const
  have hu := uniform hc hN (fun z hz => (transverse_radius hc hp z hz).2)
  filter_upwards [hu, self_mem_nhdsWithin] with r hr (h₀ : 0 < r)
  intro z hz hi
  have hh := side_constant hc hN hr hz hy hi
  change Inside C (p + a • (x-p) + r • ((p + a • (x-p)) - p)) at hh
  rw [add_sub_cancel_left, smul_smul, add_assoc, ← add_smul] at hh
  exact hl _ (lt_add_of_pos_right _ (mul_pos h₀ (zero_lt_one.trans_le ha))) hh

end Coverage
end PositiveCycles
