/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coefficient
public import PositiveCycles.OrbitFacts
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith

/-! # Sign witnesses on a local return section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

variable {f g : Field} {C U : Orbit} {p : Point}

def PairPersists (f : Field) (p : Point) : Prop :=
  ∀ᶠ g in 𝓝 f, Equilibrium g p → ¬ (Nest g p).Subsingleton

def PersistsIn (f : Field) (p : Point) (U : Set Point) : Prop :=
  ∀ᶠ g in 𝓝 f, Equilibrium g p → ∃ A ∈ Nest g p, A ⊆ U

theorem PersistsIn.pair {V : Set Point} (ha : PersistsIn f p U) (hb : PersistsIn f p V)
    (hd : Disjoint U V) : PairPersists f p := by
  filter_upwards [ha, hb] with g hu hv
  intro he hs
  obtain ⟨A, ha, hau⟩ := hu he
  obtain ⟨B, hb, hbv⟩ := hv he
  have heq := hs ha hb
  subst B
  obtain ⟨x, hx⟩ := ha.1.1.nonempty
  exact Set.disjoint_left.mp hd (hau hx) (hbv hx)

theorem interior_zero {a b : ℝ} {D : ℝ → ℝ} (hab : a < b)
    (hc : ContinuousOn D (Icc a b)) (h : D a * D b < 0) :
    ∃ s ∈ Ioo a b, D s = 0 := by
  rcases mul_neg_iff.mp h with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact intermediate_value_Ioo' hab.le hc (show 0 ∈ Ioo (D b) (D a) from ⟨hn, hp⟩)
  · exact intermediate_value_Ioo hab.le hc (show 0 ∈ Ioo (D a) (D b) from ⟨hn, hp⟩)

theorem isolated_of_analytic {a b s : ℝ} {D : ℝ → ℝ}
    (hD : AnalyticOnNhd ℝ D (Icc a b)) (ha : D a ≠ 0)
    (hs : s ∈ Ioo a b) (hz : D s = 0) : IsolatedZero D s := by
  refine ⟨hz, ?_⟩
  by_contra hn
  have hf : ∃ᶠ t in 𝓝[≠] s, D t = 0 := hn
  have he := hD.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_Icc (Ioo_subset_Icc_self hs) hf
  exact ha (he (left_mem_Icc.mpr (hs.1.trans hs.2).le))

namespace ReturnWindow
variable (W : ReturnWindow f C p U)

theorem positive : 0 < W.r := W.small.1

theorem endpoint_continuous :
    ContinuousAt (fun g => W.D g (-W.r)) f ∧ ContinuousAt (fun g => W.D g W.r) f := by
  have hle := neg_le_self W.positive.le
  exact ⟨W.continuous.self_of_nhds _ (left_mem_Icc.mpr hle),
    W.continuous.self_of_nhds _ (right_mem_Icc.mpr hle)⟩

theorem one (h : W.D f (-W.r) * W.D f W.r < 0) : PersistsIn f p U := by
  have hc := W.endpoint_continuous.1.mul W.endpoint_continuous.2
  filter_upwards [W.returns, hc.eventually (gt_mem_nhds h)] with g hg hs
  intro he
  obtain ⟨s, hs', hz⟩ := interior_zero (neg_lt_self W.positive) hg.1.continuousOn hs
  have hne : W.D g (-W.r) ≠ 0 := left_ne_zero_of_mul hs.ne
  obtain ⟨A, ha, hu, -⟩ := hg.2.2 he s hs' (isolated_of_analytic hg.1 hne hs' hz)
  exact ⟨A, ha, hu⟩

theorem two : ∀ᶠ g in 𝓝 f, W.D g (-W.r) * W.D g 0 < 0 →
    W.D g 0 * W.D g W.r < 0 → PairPersists g p := by
  have hr := W.positive
  filter_upwards [eventually_eventually_nhds.mpr W.returns, W.continuous] with g hg hc
  intro hl hu
  have hm := hc 0 ⟨by linarith, hr.le⟩
  have hle := neg_le_self hr.le
  have hg₁ := (hc _ (left_mem_Icc.mpr hle)).mul hm
  have hg₂ := hm.mul (hc _ (right_mem_Icc.mpr hle))
  filter_upwards [hg, hg₁.eventually (gt_mem_nhds hl), hg₂.eventually (gt_mem_nhds hu)]
    with k hk hleft hright
  intro he hsub
  have hd := hk.1.continuousOn
  obtain ⟨s, hs, hz⟩ := interior_zero (neg_lt_zero.mpr hr)
    (hd.mono (Icc_subset_Icc_right hr.le)) hleft
  obtain ⟨t, ht, ht₀⟩ := interior_zero hr
    (hd.mono (Icc_subset_Icc_left (neg_nonpos.mpr hr.le))) hright
  have hs' : s ∈ Ioo (-W.r) W.r := ⟨hs.1, hs.2.trans hr⟩
  have ht' : t ∈ Ioo (-W.r) W.r := ⟨(neg_lt_zero.mpr hr).trans ht.1, ht.2⟩
  have hne : W.D k (-W.r) ≠ 0 := left_ne_zero_of_mul hleft.ne
  obtain ⟨A, hA, _, ha⟩ := hk.2.2 he s hs' (isolated_of_analytic hk.1 hne hs' hz)
  obtain ⟨B, hB, _, hb⟩ := hk.2.2 he t ht' (isolated_of_analytic hk.1 hne ht' ht₀)
  have heq := hsub hA hB
  subst B
  exact (hs.2.trans ht.1).ne ((hb s hs').mp ((ha s hs').mpr rfl))

end ReturnWindow
end PositiveCycles
