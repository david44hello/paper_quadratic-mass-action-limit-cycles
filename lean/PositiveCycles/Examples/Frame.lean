/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.StrictBounds
import Mathlib.Tactic.Ring

/-! # Strict inward velocities in affine images of the annulus -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter Topology

/-- A fixed chart and the velocity map for its inverse. -/
structure Frame where
  e : Point ≃ₜ Point
  L : Point → Point
  cont : Continuous L
  zero : L 0 = 0
  odd : ∀ w, L (-w) = -L w
  deriv : ∀ {γ : ℝ → Point} {w : Point} {s : ℝ}, HasDerivAt γ w s →
    HasDerivAt (e.symm ∘ γ) (L w) s

def Frame.controls (c : Frame) (G : Field) : Prop :=
  ∀ z ∈ K, StrictBounds z (c.L (G.eval (c.e z))) (G.trace (c.e z))

theorem StrictBounds.enters {γ : ℝ → Point} {w : Point} {d : ℝ} (hz : γ 0 ∈ K)
    (h : StrictBounds (γ 0) w d) (hd : HasDerivAt γ (-w) 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), γ t ∈ interior K := by
  obtain ⟨hu,hv⟩ := local_derivatives hd
  have hE : HasDerivAt (E ∘ γ) (-energySlope (γ 0) w) 0 := by
    convert energy_motion hu hv using 1
    · rfl
    simp only [energySlope,Prod.fst_neg,Prod.snd_neg]
    ring
  have h₁ := positive_right (hE.sub_const (μ/32)) (sub_nonneg.mpr hz.1)
    (fun he => neg_pos.mpr (h.2.1 (sub_eq_zero.mp he)))
  have h₂ := positive_right (hE.const_sub (μ/16)) (sub_nonneg.mpr hz.2.1)
    (fun he => by rw [neg_neg]; exact h.2.2.1 (sub_eq_zero.mp he).symm)
  have h₃ : ∀ᶠ t in 𝓝[>] (0:ℝ), ρ (γ t) < R^2 :=
    ((continuous_ρ.continuousAt.comp hd.continuousAt).eventually
      (gt_mem_nhds (strict_rim hz))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h₁,h₂,h₃] with t h₁ h₂ h₃
  exact strict_interior (sub_pos.mp h₁) (sub_pos.mp h₂) h₃

namespace Frame

variable {c : Frame} {G : Field} {z : Point}

theorem preimage_mem (hz : z ∈ c.e '' K) : c.e.symm z ∈ K := by
  rwa [c.e.image_eq_preimage_symm] at hz

theorem bounds (hc : c.controls G) (hz : z ∈ c.e '' K) :
    StrictBounds (c.e.symm z) (c.L (G.eval z)) (G.trace z) := by
  simpa only [Homeomorph.apply_symm_apply] using hc _ (preimage_mem hz)

theorem trapped (hc : c.controls G) (pb : BackwardTrapping) :
    ∃ S : Orbit, PeriodicOrbit G S ∧ S ⊆ c.e '' K := by
  have hk := compact_K.image c.e.continuous
  apply pb _ _ hk (nonempty_K.image c.e)
  · intro z hz hzero
    apply (bounds hc hz).1
    rw [show G.eval z = 0 from hzero,c.zero]
  · intro z hz γ hγ hd
    subst z
    have h₀ := (frontier_subset_closure.trans_eq hk.isClosed.closure_eq) hz
    have hh := c.deriv hd
    rw [c.odd] at hh
    have hn := StrictBounds.enters (γ := c.e.symm ∘ γ) (preimage_mem h₀) (bounds hc h₀) hh
    filter_upwards [hn] with t ht
    rw [← c.e.image_interior]
    exact ⟨_,ht,c.e.apply_symm_apply _⟩

end Frame

end PositiveCycles.Examples
