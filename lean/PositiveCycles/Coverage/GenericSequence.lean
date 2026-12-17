/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.PictureData
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity

/-! # A sequence of strict generic perturbations

Approach the original field simultaneously in the positive margin
parameter and in all twelve coefficients. This also controls the size
of the second perturbation after the first uniform increase.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {f : Field}

theorem margin_closure (hf : Faces f) :
    ((0:ℝ), f) ∈ closure {w : ℝ × Field | 0 < w.1 ∧ Margin w.2 w.1 ∧ Generic w.2} := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hU
  have hw : ∀ᶠ ε in 𝓝[>] (0:ℝ), W ∈ 𝓝 (inflate f ε) :=
    (inflate_limit f).eventually (eventually_eventually_nhds.mpr hW)
  obtain ⟨ε,hε,hv,hw'⟩ := (eventually_mem_nhdsWithin.and
    ((Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ V from hV)).and hw)).exists
  have hm : {k | Margin k ε} ∈ 𝓝 (inflate f ε) := open_faces hf hε
  obtain ⟨k,⟨hk,hk'⟩,hg⟩ := mem_closure_iff_nhds.mp (generic_dense (inflate f ε)) _
    (inter_mem hw' hm)
  exact ⟨(ε,k), hVW ⟨hv,hk⟩, hε, hk', hg⟩

theorem generic_sequence (hf : Faces f) :
    ∃ (ε : ℕ → ℝ) (g : ℕ → Field), Tendsto ε atTop (𝓝[>] 0) ∧
      Tendsto g atTop (𝓝 f) ∧ ∀ j, 0 < ε j ∧ Margin (g j) (ε j) ∧ Generic (g j) := by
  let _ : FirstCountableTopology Field :=
    (show IsInducing Field.coeffs from ⟨rfl⟩).firstCountableTopology
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (margin_closure hf)
  rw [nhds_prod_eq] at ht
  refine ⟨fun j => (w j).1, fun j => (w j).2, ?_, ht.snd, hw⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨ht.fst, Eventually.of_forall (fun j => (hw j).1)⟩

theorem second_perturbation {ε : ℕ → ℝ} {g : ℕ → Field}
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hg : Tendsto g atTop (𝓝 f)) :
    Tendsto (fun j => (g j).coeffs - (inflate f (ε j)).coeffs) atTop (𝓝 0) := by
  have h₁ := (coeffs_continuous.tendsto f).comp hg
  have h₂ := (coeffs_continuous.tendsto f).comp ((inflate_limit f).comp hε)
  simpa only [sub_self, Function.comp_def] using h₁.sub h₂

theorem Margin.faces {k : Field} {ε : ℝ} (h : Margin k ε) (he : 0 < ε) :
    Faces k ∧ ∀ p, Equilibrium k p → 0 ≤ p.1 → 0 ≤ p.2 → Positive p := by
  have hp (s : ℝ) (hs : 0 ≤ s) : 0 < k.P.eval (0,s) ∧ 0 < k.Q.eval (s,0) := by
    have ha : 0 < ε/2*(1+s^2) := by positivity
    exact ⟨ha.trans_le (h s hs).1, ha.trans_le (h s hs).2⟩
  refine ⟨⟨fun s hs => (hp _ hs).1.le, fun s hs => (hp _ hs).2.le⟩, ?_⟩
  rintro ⟨x,y⟩ hh (hx : 0 ≤ x) (hy : 0 ≤ y)
  constructor
  · refine hx.lt_of_ne ?_
    rintro rfl
    exact (hp y hy).1.ne' (congrArg Prod.fst hh)
  · refine hy.lt_of_ne ?_
    rintro rfl
    exact (hp x hx).2.ne' (congrArg Prod.snd hh)

end Coverage
end PositiveCycles
