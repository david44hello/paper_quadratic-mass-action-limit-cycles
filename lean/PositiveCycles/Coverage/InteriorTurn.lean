/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Direction
public import PositiveCycles.Coverage.Contours
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Moving the reference point inside a periodic contour

The ratio of the two radii has a continuous principal log. A point on the
negative ray would place the new center beyond the boundary of the region.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

theorem plane_sub_ne {z p : Point} (h : z ≠ p) : plane (z-p) ≠ 0 :=
  fun he => h (sub_eq_zero.mp (plane_injective (show plane (z-p) = plane 0 from he)))

theorem plane_scale {x y : Point} {r : ℝ} (h : plane x = r * plane y) :
    x = r • y := by
  apply Prod.ext
  · simpa [plane] using congrArg Complex.re h
  · simpa [plane] using congrArg Complex.im h

theorem interior_ratio {f : Field} {C : Orbit} {p q z : Point}
    (hc : PeriodicOrbit f C) (hp : Surrounds f C p) (hq : Inside C q) (hz : z ∈ C) :
    plane (z-q) / plane (z-p) ∈ Complex.slitPlane := by
  have hn : z ≠ p := fun e => hp.2.1 (e ▸ hz)
  apply slit_of_no_opposite (plane_sub_ne hn)
  intro r hr he
  have hs := plane_scale he
  rcases hr.eq_or_lt with h | h
  · rw [h, zero_smul] at hs
    exact hq.1 (sub_eq_zero.mp hs ▸ hz)
  · have heq : p + (1-r) • (z-p) = q := by
      rw [sub_smul, one_smul, ← hs]
      abel
    exact star_outside hc hp hz (show 1 < 1-r by linarith) (heq.symm ▸ hq)

theorem interior_turn {f : Field} {C : Orbit} {p q : Point} {γ : ℝ → Point} {T : ℝ}
    (hc : PeriodicOrbit f C) (hp : Surrounds f C p) (h : Oriented f C p γ T)
    (hq : Inside C q) : OneTurn (fun t => Slices.plane (γ t - q)) T := by
  obtain ⟨_, hper, he, _, ⟨_, _, hd⟩, g, hg, eg, hT⟩ := h
  have hγ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hd t).1.continuousAt
  have hmem (t : ℝ) : γ t ∈ C := he ▸ mem_range_self _
  have hn (t : ℝ) : plane (γ t-p) ≠ 0 :=
    plane_sub_ne fun e => hp.2.1 (e ▸ hmem t)
  let k := fun t => plane (γ t-q) / plane (γ t-p)
  have hs (t) : k t ∈ Complex.slitPlane := interior_ratio hc hp hq (hmem t)
  have hk : Continuous k := (plane_continuous.comp (hγ.sub continuous_const)).div
    (plane_continuous.comp (hγ.sub continuous_const)) hn
  have heq : k T = k 0 := by unfold k; rw [show γ T = γ 0 by simpa using hper 0]
  refine ⟨fun t => Complex.log (k t) + g t, (hk.clog hs).continuousOn.add hg, ?_, ?_⟩
  · intro t ht
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs t)), eg t ht]
    exact div_mul_cancel₀ _ (hn t)
  · simp only [heq, hT, add_assoc]

end Coverage
end PositiveCycles
