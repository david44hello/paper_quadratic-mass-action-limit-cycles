/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Annular
import Mathlib.Tactic.Linarith

/-! # Arbitrarily thin annuli with the specified cycle as their central circle -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

def RingAbout (C U : Orbit) (p : Point) (ε : ℝ) : Prop :=
  IsOpen U ∧ C ⊆ U ∧ p ∉ U ∧
  (∃ h : C ≃ₜ Metric.sphere (0:ℂ) 1, ∀ z : C,
    (h z : ℂ) = Slices.plane (z.val-p) / (‖Slices.plane (z.val-p)‖:ℂ)) ∧
  ∃ e : (C × Ioo (1-ε) (1+ε)) ≃ₜ U,
    ∀ z t, (e (z,t) : Point) = p + (t:ℝ) • (z.val-p)

theorem uniform_band {C V : Orbit} {p : Point}
    (hc : IsCompact C) (ho : IsOpen V) (hv : C ⊆ V) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ C, ∀ t ∈ Ioo (1-ε) (1+ε), rayPoint p z t ∈ V := by
  let F := Function.uncurry (rayPoint p)
  have hf : Continuous F := by unfold F Function.uncurry rayPoint; fun_prop
  have hs : C ×ˢ ({1} : Set ℝ) ⊆ F ⁻¹' V := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    obtain rfl : t = 1 := ht
    simpa [F,rayPoint] using hv hz
  obtain ⟨U,W,_,hw,hu,hw',hs'⟩ :=
    generalized_tube_lemma hc isCompact_singleton (ho.preimage hf) hs
  obtain ⟨r,hr,hin⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hw' (mem_singleton _)))
  filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with ε hε
  intro z hz t ht
  apply hs' (a := (z,t))
  refine ⟨hu hz, hin ?_⟩
  change dist t 1 < r
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1,ht.2]

open Polar in
theorem thin_ring {f : Field} {C V : Orbit} {p : Point}
    (hc : PeriodicOrbit f C) (hp : Surrounds f C p) (ho : IsOpen V) (hv : C ⊆ V) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < 1 ∧ ∃ U, RingAbout C U p ε ∧ U ⊆ V := by
  obtain ⟨h,hh⟩ := homeo hc hp
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds,
    uniform_band (p := p) hc.compact ho hv] with ε (hε : 0 < ε) he hsmall
  refine ⟨he,band p h ε,⟨band_open hp h ε, band_contains hp hh hε he,
    fun hin => band_away (⟨p,hin⟩ : band p h ε) rfl, ⟨h,hh⟩, band_homeo hp hh he⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have hm := hsmall _ (pointOn h u).property (scale h u) hu
  rwa [recover_point hp hh u] at hm

end Coverage
end PositiveCycles
