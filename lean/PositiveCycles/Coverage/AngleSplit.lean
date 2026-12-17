/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.AngleReturn
public import PositiveCycles.SignChange

/-! # One sign of the constant output angle splits a semistable cycle

Choose the sign after fixing the two endpoints. Both their signs persist.
The first variation forces the opposite sign at the old fixed point.
There is a genuine sign change in each of the two intervening intervals.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open SignChange

variable {f : Field} {p : Point} {C U : Orbit}

theorem choose_angle (W : ReturnWindow f C p U) (hc : LimitCycle f C)
    {x : ℝ} (hx : x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), x * W.D (rotated (σ*t) f) 0 < 0 := by
  obtain ⟨a,ha,hd⟩ := angle_displacement W hc
  have hu := Slices.up_of_pos hd (by rw [rotated_zero]; exact W.fixed) ha
  rcases hx.lt_or_gt with hl | hr
  · refine ⟨1,Or.inl rfl,?_⟩
    filter_upwards [hu.2] with t ht
    rw [one_mul]
    exact mul_neg_of_neg_of_pos hl ht
  · refine ⟨-1,Or.inr rfl,?_⟩
    filter_upwards [neg_side.eventually hu.1] with t ht
    rw [neg_one_mul]
    exact mul_neg_of_pos_of_neg hr ht

theorem turned_near (σ : ℝ) (f : Field) :
    Tendsto (fun t => rotated (σ*t) f) (𝓝[>] 0) (𝓝 f) := by
  have he : Tendsto (fun t => σ*t) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => σ*t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  exact (angle_limit f).comp he

theorem angle_splits {W : ReturnWindow f C p U} (hc : LimitCycle f C)
    (hw : Controlled W) (hs : Semi (W.D f) 0)
    {V : Orbit} (ho : IsOpen V) (hv : C ⊆ V) {δ : ℝ} (hd : 0 < δ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ s ∈ Ioo (-δ) 0, ∃ r ∈ Ioo 0 δ,
        Changes (W.D (rotated (σ*t) f)) s ∧ Changes (W.D (rotated (σ*t) f)) r ∧
        ∃ A B, A ≠ B ∧ Realizes W (rotated (σ*t) f) V s A ∧ Realizes W (rotated (σ*t) f) V r B := by
  obtain ⟨b,hb,hn,hall⟩ := splits hw hs ho hv δ hd
  obtain ⟨hbδ,hbr⟩ := lt_min_iff.mp hb.2
  obtain ⟨σ,hσ,hneg⟩ := choose_angle W hc (left_ne_zero_of_mul hn.ne')
  have hs₀ : -b ∈ Icc (-W.r) W.r :=
    ⟨neg_le_neg hbr.le,(neg_neg_of_pos hb.1).le.trans W.small.1.le⟩
  have he := endpoint W hs₀ (left_ne_zero_of_mul hn.ne')
  refine ⟨σ,hσ,?_⟩
  filter_upwards [(turned_near σ f).eventually hall, (turned_near σ f).eventually he, hneg]
    with t ht ht' ht₀
  have hl := SignChange.opposite ht₀ ht'
  rw [mul_comm] at hl
  have hr := SignChange.opposite hl ht.2.1
  obtain ⟨s,hs',r,hr',h₁,h₂,h₃⟩ := ht.2.2 hl hr
  exact ⟨s,⟨(neg_lt_neg hbδ).trans hs'.1, hs'.2⟩,r,⟨hr'.1,hr'.2.trans hbδ⟩,h₁,h₂,h₃⟩

end Coverage
end PositiveCycles
