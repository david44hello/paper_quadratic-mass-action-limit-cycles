/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SignChange.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stable endpoint signs on arbitrarily small return intervals -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace SignChange

variable {f : Field} {p : Point} {C U : Orbit} {W : ReturnWindow f C p U}

theorem neg_side : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact neg_neg_of_pos hr

theorem endpoint (W : ReturnWindow f C p U) {s : ℝ} (hs : s ∈ Icc (-W.r) W.r)
    (hn : W.D f s ≠ 0) : ∀ᶠ g in 𝓝 f, 0 < W.D f s * W.D g s :=
  (continuousAt_const.mul (W.continuous.self_of_nhds s hs)).eventually
    (lt_mem_nhds (mul_self_pos.mpr hn))

theorem shrink (hw : Controlled W) {V : Orbit} (ho : IsOpen V) (hv : C ⊆ V)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (0:ℝ) (min ε W.r) ∧
      ∀ᶠ g in 𝓝 f, Returns W g r ∧
        (0 < W.D f (-r) * W.D g (-r) ∧ 0 < W.D f r * W.D g r) ∧
        ∀ s ∈ Ioo (-r) r, IsolatedZero (W.D g) s → ∃ A, Realizes W g V s A := by
  obtain ⟨G,hG,I,hI,hsub⟩ := mem_nhds_prod_iff.mp (hw.2 V ho hv)
  obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp hI
  have hp := lt_min (lt_min hε W.positive) hb
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hp).filter_mono
    nhdsWithin_le_nhds] with r hr hr'
  have hpos : 0 < r := hr
  have hm := (lt_min_iff.mp hr').1
  have hl := (lt_min_iff.mp hm).2
  have he := Icc_subset_Icc (neg_le_neg hl.le) hl.le
  have h₁ := he (left_mem_Icc.mpr (neg_le_self hpos.le))
  have h₂ := he (right_mem_Icc.mpr (neg_le_self hpos.le))
  have hu := endpoint W h₁ (mt (hw.1 _ h₁).mp (neg_ne_zero.mpr hpos.ne'))
  have hw' := endpoint W h₂ (mt (hw.1 _ h₂).mp hpos.ne')
  refine ⟨⟨hpos,hm⟩,?_⟩
  filter_upwards [W.returns,hG,hu,hw'] with g hg hmem hx hy
  refine ⟨⟨fun s hs => hg.1 s (he hs),fun s hs => hg.2.1 s (he hs)⟩,⟨hx,hy⟩,?_⟩
  intro s hs
  have hi : s ∈ I := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_lt.mpr hs).trans (lt_min_iff.mp hr').2
  exact hsub (a := (g,s)) ⟨hmem,hi⟩

theorem product_keep {a b c d : ℝ} (hc : 0 < a*c) (hd : 0 < b*d) :
    0 < (a*b)*(c*d) := by
  rw [show a*b*(c*d) = a*c*(b*d) by ring]
  exact mul_pos hc hd

end SignChange
end PositiveCycles
