/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Inner
public import PositiveCycles.Lienard.Middle
public import PositiveCycles.Pairing
import Mathlib.Tactic.Linarith

/-! # Excluding two cycles by comparing the weighted flux on two halves

On each half of the smaller cycle choose the exponent that makes its
characteristic primitive return to zero. The one-arc inequalities give
a strict order of the two exponents. The comparisons between the nested
arcs give the opposite order. The argument tolerates multiple traversals
and independent positive continuous time rescalings.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard

theorem not_matched : ¬ Matched := by
  rintro ⟨L,M,f,g,h,i,hL,hM,hfg,hhi,h₁,h₂,h₃,h₄⟩
  have hleft := f.inner
  have hright := h.inner
  rw [hL,one_mul] at hleft
  rw [hM,neg_one_mul,← h₁,← h₂] at hright
  have hc : h.c < f.c := by
    rcases lt_trichotomy h.c f.c with ht|he|ht
    · exact ht
    · rw [he] at hright
      linarith only [hleft,hright]
    · have ha := W_compare f.bottom (Or.inl le_rfl) ht
      have hb := W_compare f.top (Or.inr le_rfl) ht
      linarith only [ha,hb,hleft,hright]
  have hl := hfg.outer
  have hr := hhi.outer
  rw [hL,one_mul] at hl
  rw [hM,neg_one_mul,← h₁,← h₂,← h₃,← h₄] at hr
  have ha := W_compare hfg.low (Or.inl f.bottom.le) hc
  have hb := W_compare hfg.high (Or.inr f.top.le) hc
  linarith only [ha,hb,hl,hr]

/-- Any two periodic images in the given strip intersect. -/
theorem comparison : Comparison := comparison_of_not_matched not_matched

end Lienard
end PositiveCycles
