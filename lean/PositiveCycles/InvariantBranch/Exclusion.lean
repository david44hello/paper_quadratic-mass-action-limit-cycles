/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Damping
public import PositiveCycles.WeightSign
import Mathlib.Tactic.Linarith

/-! # An invariant second isocline rules out two occupied nests -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Charts Four

variable {f : Field} {p q : Point}

theorem same_half (hn : Normal f) {C D : Orbit} (hc : C ∈ Nest f p)
    (hd : D ∈ Nest f q) (h₁ : ∀ z ∈ C, 0 < z.1) (h₂ : ∀ z ∈ D, z.1 < 0) : False := by
  have hp (z) (hz : z ∈ C) : 0 < (1:ℝ)*z.1 := by simpa using h₁ z hz
  have hq (z) (hz : z ∈ D) : 0 < (-1:ℝ)*z.1 := by simpa using h₂ z hz
  obtain ⟨x,hx,hx'⟩ := root hn hc.1.1 hp
  obtain ⟨y,hy,hy'⟩ := root hn hd.1.1 hq
  unfold damping at hx' hy'
  have he : f.Q.xy = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_pos.mpr ((h₂ _ hy).trans (h₁ _ hx))).ne'
    linarith
  refine no_flat hn ?_ hc hp
  intro u
  simp only [he,zero_mul,add_zero] at hx'
  simp [damping,he,hx']

theorem excludes (I : Isocline f p q) (_hne : p ≠ q)
    (hp : Occupied f p) (hq : Occupied f q) :
    ¬ Invariant f I.divider := by
  intro hi
  obtain ⟨C,hC⟩ := hp
  obtain ⟨D,hD⟩ := hq
  obtain ⟨L,w,hn,he⟩ := normalize I.divider_proper hi hC
  apply same_half hn (pull_nest L w f hC) (pull_nest L w f hD)
  · rintro _ ⟨z,hz,rfl⟩
    rw [he]
    exact I.positive_direct hC z hz
  · rintro _ ⟨z,hz,rfl⟩
    rw [he]
    have hh := I.reverse.positive_direct hD z hz
    simpa only [Isocline.reverse,Line.negate_eval,neg_pos] using hh

end InvariantBranch
end PositiveCycles
