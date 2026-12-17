/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.PeriodPath
public import PositiveCycles.Coverage.Additivity
public import PositiveCycles.Coverage.InteriorTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # The index sum inside an old periodic contour

The old center and the new equilibrium need not agree. For an exterior
point the ratio to the constant radius from that point to the old center
avoids the negative ray. For an interior point the radius winds once.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Slices Circuit
open scoped Classical

theorem exterior_ratio {f : Field} {C : Orbit} {p q z : Point}
    (hc : PeriodicOrbit f C) (hp : Surrounds f C p) (hq : ¬ Inside C q)
    (hz : z ∈ C) (hn : z ≠ q) : plane (z-q) / plane (p-q) ∈ Complex.slitPlane := by
  have he : p ≠ q := fun e => hq (e ▸ hp.2)
  apply slit_of_no_opposite (plane_sub_ne he)
  intro r hr hh
  have hs := plane_scale hh
  rcases hr.eq_or_lt with h | h
  · rw [h, zero_smul] at hs
    exact hn (sub_eq_zero.mp hs)
  · have ht : (1-r)⁻¹ ∈ Ico (0:ℝ) 1 :=
      ⟨(inv_pos.mpr (by linarith : 0 < 1-r)).le, inv_lt_one_of_one_lt₀ (by linarith)⟩
    have hv : z-p = (1-r) • (q-p) := by
      rw [sub_smul, one_smul, ← neg_sub p q, smul_neg, ← hs]
      abel
    have hi := star_inside hc hp hz ht
    rw [hv, inv_smul_smul₀ (by linarith : 1-r ≠ 0), add_sub_cancel] at hi
    exact hq hi

theorem exterior_zero {f : Field} {C : Orbit} {p q : Point} {c : Circuit}
    (hc : PeriodicOrbit f C) (hp : Surrounds f C p) (hq : ¬ Inside C q)
    (hs : c.trace ⊆ C) (hn : q ∉ c.trace) : c.Change (radius q) 0 := by
  have he : plane (p-q) ≠ 0 := plane_sub_ne (fun e => hq (e ▸ hp.2))
  let k := fun z => plane (z-q) / plane (p-q)
  have hk : Continuous k := (plane_continuous.comp (continuous_id.sub continuous_const)).div_const _
  have hv (z) (hz : z ∈ c.trace) : k z ∈ Complex.slitPlane :=
    exterior_ratio hc hp hq (hs hz) (fun e => hn (e ▸ hz))
  refine of_log (g := fun z => Complex.log (k z) + Complex.log (plane (p-q)))
    ((hk.continuousOn.clog hv).add continuousOn_const) ?_
  intro z hz
  rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hv z hz)),
    Complex.exp_log he]
  exact div_mul_cancel₀ _ he

theorem old_sum {f k : Field} {C : Orbit} {p : Point} {γ : ℝ → Point} {T : ℝ}
    {E : Finset Point} (hc : PeriodicOrbit f C) (hp : Surrounds f C p)
    (h : Oriented f C p γ T)
    (hw : OneTurn (fun t => Slices.plane (k.eval (γ t))) T)
    (hE : ∀ z, Equilibrium k z ↔ z ∈ E) (hs : ∀ z ∈ E, k.det z ≠ 0) :
    (∑ q ∈ E, if Inside C q then Real.sign (k.det q) else 0) = 1 := by
  obtain ⟨ht,hper,he,_,⟨_,_,hd⟩,_⟩ := id h
  have hγ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hd t).1.continuousAt
  obtain ⟨c,hc',hturn⟩ := Circuit.of_periodic ht hγ (by simpa using hper 0)
  rw [he] at hc'
  have hm : c.Change (fun z => plane (k.eval z)) (1 * (2*π)) := by
    rw [one_mul]
    exact hturn _ hw
  symm
  apply Circuit.index_sum (P := Inside C) hE hs hm
  intro q hq
  by_cases hi : Inside C q
  · simp only [hi, ↓reduceIte]
    exact hturn _ (interior_turn hc hp h hi)
  · simp only [hi, ↓reduceIte]
    refine exterior_zero hc hp hi hc' (fun hz => hm.ne hz ?_)
    rw [show k.eval q = 0 from (hE q).mpr hq]
    rfl

end Coverage
end PositiveCycles
