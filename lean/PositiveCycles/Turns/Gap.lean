/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Bounds for finite increments of the two half-squares -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

open Strip
variable {n : ℝ}

theorem gap_deriv (h : Wing s k T m u) (H : Wing s k T n U) (hm : m ≤ n)
    (ht : t ∈ Ioo T m) :
    HasDerivAt (gap U u) (s*(U t-u t)) t := by
  have he := (H.deriv _ ⟨ht.1,ht.2.trans_le hm⟩).sub (h.deriv _ ht)
  rw [show s*U t-k t-(s*u t-k t) = s*(U t-u t) by ring] at he
  exact he

theorem gap_bound (d : Strip k T M) (h : Wing s k T m u) (H : Wing s k T n U)
    (hm : m ≤ n) (hn : n ≤ M) (ht : t ∈ Ioo T m) :
    -(coeff d.c n t * gap U u t) ≤ s*(U t-u t) ∧
      s*(U t-u t) ≤ coeff d.c n t * gap U u t := by
  have ht' := Ioo_subset_Icc_self ht
  have hu := wing_le h H hm (fun _ _ => le_rfl) d hn ht'
  have hv := h.nonneg ht'
  have hp := H.lower d hn (show t ∈ Icc T n from ⟨ht'.1,ht'.2.trans hm⟩)
  have h₀ := mul_pos d.small (sqrt_pos.mpr (sub_pos.mpr (ht.2.trans_le hm)))
  have he : U t-u t ≤ coeff d.c n t * gap U u t := by
    rw [coeff,div_mul_eq_mul_div,le_div_iff₀ h₀]
    unfold gap half
    linarith only [mul_le_mul_of_nonneg_right (hp.trans (le_add_of_nonneg_right hv))
      (sub_nonneg.mpr hu)]
  rcases h.sign with e|e <;> rw [e] <;> constructor <;> linarith

theorem sandwich (d : Strip k T M) (h : Wing s k T m u) (H : Wing s k T n U)
    (hm : m ≤ n) (hn : n ≤ M) (ht : t ∈ Icc T m) :
    gap U u t / weight d.c n t ≤ B k T M n - B k T M m ∧
      B k T M n - B k T M m ≤ weight d.c n t * gap U u t := by
  have hu := weighted_up (gap_cont h H hm) hm (c := d.c)
    fun _ hx => ⟨_,gap_deriv h H hm hx,(gap_bound d h H hm hn hx).1⟩
  have hv := weighted_down (gap_cont h H hm) hm (c := d.c)
    fun _ hx => ⟨_,gap_deriv h H hm hx,(gap_bound d h H hm hn hx).2⟩
  have he := H.envelope d hn (show m ∈ Icc T n from ⟨h.length.le,hm⟩)
  rw [← show gap U u m = half U m by rw [gap,h.end_half,sub_zero]] at he
  exact ⟨(hu ht (right_mem_Icc.mpr h.length.le) ht.2).trans he.1,
    he.2.trans (hv ht (right_mem_Icc.mpr h.length.le) ht.2)⟩

theorem gap_pos (d : Strip k T M) (h : Wing s k T m u) (H : Wing s k T n U)
    (hm : m < n) (hn : n ≤ M) (ht : t ∈ Icc T m) : 0 < gap U u t := by
  have h₁ := d.incB (show m ∈ Icc T M from ⟨h.length.le,hm.le.trans hn⟩)
    (show n ∈ Icc T M from ⟨H.length.le,hn⟩) hm
  exact pos_of_mul_pos_right ((sub_pos.mpr h₁).trans_le (sandwich d h H hm.le hn ht).2)
    (weight_pos _ _ _).le

end Turns
end PositiveCycles
