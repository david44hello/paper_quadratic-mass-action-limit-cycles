/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Approximation
import Mathlib.Tactic.Linarith

/-! # Bounded complementary components and coefficientwise approximation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

variable {f : Field} {C D : Orbit} {p q : Point}

/-- A ray from a bounded component has to meet its boundary. -/
theorem Inside.hit (h : Inside C p) (v : Point) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ p + t • v ∈ C := by
  obtain ⟨hp, R, hR⟩ := h
  by_contra! hn
  let g := fun t : ℝ => p + t • v
  have hg : Continuous g := by unfold g; fun_prop
  have hs : g '' Ici 0 ⊆ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hn t ht
  have hh : p ∈ g '' Ici 0 := ⟨0, le_rfl, by simp [g]⟩
  have hc := (isPreconnected_Ici.image g hg.continuousOn).subset_connectedComponentIn hh hs
  have hpr := hR p (hc hh)
  let t := (R + ‖p‖ + 1) / ‖v‖
  have hv' := norm_pos_iff.mpr hv
  have ht : 0 ≤ t := div_nonneg (by linarith [norm_nonneg p]) hv'.le
  have hb : ‖p + t • v‖ ≤ R := hR (g t) (hc ⟨t, ht, rfl⟩)
  have he : ‖t • v‖ = R + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hv'.ne'
  have hle := norm_sub_le (p + t • v) p
  rw [add_sub_cancel_left, he] at hle
  linarith

theorem Inside.half_plane (h : Inside C p) (l : Line) (hl : l.proper)
    (hC : ∀ z ∈ C, 0 < l.eval z) : 0 < l.eval p := by
  have hd : l.dir ≠ 0 := by
    intro he
    have hh : l.b = 0 ∧ l.a = 0 := by simpa [Line.dir, Prod.ext_iff] using he
    exact hl.elim (fun h' => h' hh.2) (fun h' => h' hh.1)
  obtain ⟨t, _, ht⟩ := h.hit l.dir hd
  simpa only [l.eval_step, l.linear_dir, mul_zero, add_zero] using hC _ ht

theorem Inside.positive (h : Inside C p) (hc : ∀ z ∈ C, Positive z) : Positive p := by
  obtain ⟨t, ht, h₁⟩ := h.hit (-1,0) (by simp)
  obtain ⟨s, hs, h₂⟩ := h.hit (0,-1) (by simp)
  have hp := (hc _ h₁).1
  have hq := (hc _ h₂).2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp hq
  exact ⟨by linarith, by linarith⟩

theorem QuadraticTheory.positive_focus (z : QuadraticTheory) (hc : PositiveCycle f C)
    (hp : Surrounds f C p) : Positive p ∧ Focus f p :=
  ⟨hp.2.positive hc.2, hp.1, z.focus f p ⟨C, hc.1, hp⟩⟩

/-- The two-contour version of the approximation. The only orbit input
used here identifies the two enclosed foci. -/
theorem approximate_from_cycles (z : QuadraticTheory) (hf : Faces f)
    (hc : PositiveCycle f C) (hd : PositiveCycle f D)
    (hdis : Disjoint {p | Inside C p} {p | Inside D p}) :
    ∃ p q, Surrounds f C p ∧ Surrounds f D q ∧ p ≠ q ∧ Approximable f p q := by
  obtain ⟨p, hp, -⟩ := z.unique f C hc.1
  obtain ⟨q, hq, -⟩ := z.unique f D hd.1
  have hne : p ≠ q := by
    rintro rfl
    exact Set.disjoint_left.mp hdis hp.2 hq.2
  obtain ⟨hp', hfp⟩ := z.positive_focus hc hp
  obtain ⟨hq', hfq⟩ := z.positive_focus hd hq
  exact ⟨p, q, hp, hq, hne, approximate_four f p q hf hp' hq' hne hfp hfq⟩

end PositiveCycles
