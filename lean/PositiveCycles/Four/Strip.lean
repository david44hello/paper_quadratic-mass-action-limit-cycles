/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Focus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # From the cubic sign condition to the full Liénard comparison hypotheses -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

theorem ratio_eq (h : Band m p l r) (hu : u ∈ Ioo l r) :
    Lienard.ratio (m.F p) (m.g p) u = m.ratio u := by
  rw [Lienard.ratio,(h.deriv_F hu).deriv,Form.g,div_div_div_cancel_right₀ (h.den_ne hu)]
  rfl

theorem away (h : Band m p l r) (hu : u ∈ Ioo l r) (hn : u ≠ slope p) :
    m.D u ≠ 0 := by
  intro he
  have hp := h.restores u hu hn
  simp [he] at hp

variable {I K : Set ℝ}

theorem rising (h : Band m p l r) (hw : ∀ u, 0 < m.W u)
    (hc : Convex ℝ I) (hi : I ⊆ Ioo l r) (hn : slope p ∉ I) :
    StrictMonoOn (Lienard.ratio (m.F p) (m.g p)) I := by
  have hd (x) (hx : x ∈ I) := h.away (hi hx) (fun he => hn (he ▸ hx))
  have hm : StrictMonoOn m.ratio I := by
    apply strictMonoOn_of_deriv_pos hc
      (fun x hx => (Form.deriv_ratio (hd x hx)).continuousAt.continuousWithinAt)
    intro x hx
    have he := hd x (interior_subset hx)
    rw [(Form.deriv_ratio he).deriv]
    exact div_pos (hw x) (sq_pos_of_ne_zero he)
  intro x hx y hy hxy
  rw [h.ratio_eq (hi hx),h.ratio_eq (hi hy)]
  exact hm hx hy hxy

theorem falling (h : Band m p l r) (hw : ∀ u, m.W u < 0)
    (hc : Convex ℝ I) (hi : I ⊆ Ioo l r) (hn : slope p ∉ I) :
    StrictAntiOn (Lienard.ratio (m.F p) (m.g p)) I := by
  have hd (x) (hx : x ∈ I) := h.away (hi hx) (fun he => hn (he ▸ hx))
  have hm : StrictAntiOn m.ratio I := by
    apply strictAntiOn_of_deriv_neg hc
      (fun x hx => (Form.deriv_ratio (hd x hx)).continuousAt.continuousWithinAt)
    intro x hx
    have he := hd x (interior_subset hx)
    rw [(Form.deriv_ratio he).deriv]
    exact div_neg_of_neg_of_pos (hw x) (sq_pos_of_ne_zero he)
  intro x hx y hy hxy
  rw [h.ratio_eq (hi hx),h.ratio_eq (hi hy)]
  exact hm hx hy hxy

theorem strip (h : Band m p l r) (hs : m.TwoIntervals I K) :
    Lienard.Strip l (slope p) r (m.F p) (m.g p) := by
  refine ⟨h.mem.1,h.mem.2,h.smooth_F,h.smooth_g,h.atF,h.atG,
    fun _ hu => h.restores_g hu,h.discriminant,?_⟩
  obtain ⟨ha,hd⟩ := Form.focus_root h.off h.focus
  have hl : Ioo l (slope p) ⊆ Ioo l r := Ioo_subset_Ioo_right h.mem.2.le
  have hr : Ioo (slope p) r ⊆ Ioo l r := Ioo_subset_Ioo_left h.mem.1.le
  have he := sq_pos_of_ne_zero (h.den_ne h.mem)
  rcases hs.W_sign ha (mul_ne_zero_iff.mp hd.ne').2 with hw|hw
  · left
    refine ⟨?_,h.rising hw (convex_Ioo _ _) hl (by simp),h.rising hw (convex_Ioo _ _) hr (by simp)⟩
    apply neg_of_mul_neg_left _ h.g'_pos.le
    rw [h.at_pole]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hw _)) he
  · right
    refine ⟨?_,h.falling hw (convex_Ioo _ _) hl (by simp),h.falling hw (convex_Ioo _ _) hr (by simp)⟩
    apply pos_of_mul_pos_left _ h.g'_pos.le
    rw [h.at_pole]
    exact div_pos (neg_pos.mpr (hw _)) he

end Band

end Four
end PositiveCycles
