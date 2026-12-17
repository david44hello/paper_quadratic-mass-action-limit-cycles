/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Nests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two extreme crossings on a line through an interior point -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace TwoMolecules

open Collar

variable {f : Field} {C : Orbit} {p v x y : Point}

theorem last_hit (hc : IsCompact C) (hx : p+v ∈ C) (hv : v ≠ 0) :
    ∃ b : ℝ, 1 ≤ b ∧ p + b • v ∈ C ∧ ∀ s, b < s → ¬ Inside C (p + s • v) := by
  let g := fun t : ℝ => p + t • v
  have hg : Continuous g := by unfold g; fun_prop
  let S := g ⁻¹' C
  have hclosed : IsClosed S := hc.isClosed.preimage hg
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const (y := p))).continuousOn
  have hb : BddAbove S := by
    refine ⟨R / ‖v‖,fun t ht => (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr ?_⟩
    have h : ‖p + t • v - p‖ ≤ R := hR (g t) ht
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _)).trans h
  have hmem : 1 ∈ S := by simpa [S,g] using hx
  have hm := hclosed.isGreatest_csSup ⟨_,hmem⟩ hb
  refine ⟨_,hm.2 hmem,hm.1,?_⟩
  intro s hs hi
  obtain ⟨t,ht,h⟩ := hi.hit v hv
  have hh : s+t ∈ S := by
    change p + (s+t) • v ∈ C
    rwa [add_smul,← add_assoc]
  linarith [hm.2 hh]

def n (f : Field) (v x y z : Point) : Point :=
  cross (f.eval z) v • v + (‖z-x‖ * ‖z-y‖) • (-(f.eval z).2,(f.eval z).1)

theorem n_axis (f : Field) (v x y z : Point) (h : z = x ∨ z = y) :
    n f v x y z = cross (f.eval z) v • v := by
  rcases h with rfl|rfl <;> simp [n]

theorem n_pos (hc : PeriodicOrbit f C)
    (hx : cross (f.eval x) v ≠ 0) (hy : cross (f.eval y) v ≠ 0)
    (z : Point) (hz : z ∈ C) : 0 < cross (f.eval z) (n f v x y z) := by
  have he : cross (f.eval z) (n f v x y z) =
      (cross (f.eval z) v)^2 + (‖z-x‖ * ‖z-y‖)*((f.eval z).1^2+(f.eval z).2^2) := by
    simp only [n,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  by_cases ht : z = x ∨ z = y
  · apply add_pos_of_pos_of_nonneg _ (by positivity)
    rcases ht with rfl|rfl
    · exact sq_pos_of_ne_zero hx
    exact sq_pos_of_ne_zero hy
  obtain ⟨h₁,h₂⟩ := not_or.mp ht
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos
    (norm_sub_pos_iff.mpr h₁) (norm_sub_pos_iff.mpr h₂)) (square_pos (hc.regular hz)))

theorem opposed (hc : PeriodicOrbit f C) (hp : Inside C p)
    (hv : v ≠ 0) (hz : p+v ∈ C) {σ : ℝ}
    (h : ∀ t : ℝ, t < 0 ∨ 1 ≤ t → 0 < σ * cross (f.eval (p+t • v)) v) : False := by
  obtain ⟨a,ha,hx,hl⟩ := before hc.compact hp hv
  obtain ⟨b,hb,hy,hr⟩ := last_hit hc.compact hz hv
  let x := p+a • v
  let y := p+b • v
  have h₁ : 0 < σ * cross (f.eval x) v := h a (Or.inl ha)
  have h₂ : 0 < σ * cross (f.eval y) v := h b (Or.inr hb)
  let N := fun w => σ • n f v x y w
  have hN : Continuous N := by unfold N n cross Field.eval Quad.eval; fun_prop
  have hn (w : Point) (hw : w ∈ C) : cross (f.eval w) (N w) ≠ 0 := by
    have h₃ := n_pos hc (right_ne_zero_of_mul h₁.ne') (right_ne_zero_of_mul h₂.ne') w hw
    have he : cross (f.eval w) (N w) = σ * cross (f.eval w) (n f v x y w) := by
      simp only [N,cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
    rw [he]
    exact mul_ne_zero (left_ne_zero_of_mul h₁.ne') h₃.ne'
  obtain ⟨u,hu,hpos,hlt⟩ := ((uniform hc hN hn).and (eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds (div_pos (neg_pos.mpr ha) h₁)).filter_mono nhdsWithin_le_nhds))).exists
  have hu' : 0 < u := hpos
  have hl' := hl (a+u*(σ*cross (f.eval x) v))
    ⟨by linarith [mul_pos hu' h₁],by linarith [(lt_div_iff₀ h₁).mp hlt]⟩
  have hr' := hr (b+u*(σ*cross (f.eval y) v)) (by linarith [mul_pos hu' h₂])
  have he : N y = (σ*cross (f.eval y) v) • v := by
    unfold N
    rw [n_axis _ _ _ _ _ (Or.inr rfl),smul_smul]
  apply hr'
  rw [add_smul,← add_assoc,← smul_smul,← he]
  refine side_constant hc hN hu hx hy ?_
  have he' : N x = (σ*cross (f.eval x) v) • v := by
    unfold N
    rw [n_axis _ _ _ _ _ (Or.inl rfl),smul_smul]
  change Inside C (p + a • v + u • N x)
  rwa [he',smul_smul,add_assoc,← add_smul]

end TwoMolecules
end PositiveCycles
