/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Stability.Entry

/-! # Local asymptotic stability in the contracting time direction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Stability

open Section LocalFlow Examples

variable {f : Field} {γ : ℝ → Point} {T : ℝ}

theorem Traversal.basin (h : Traversal f γ T) (hn : logMultiplier f γ T < 0) :
    Basin f (range γ) := by
  constructor
  · intro U ho hu
    obtain ⟨_,_,hstep⟩ := h.steps hn ho hu
    obtain ⟨V,hV,hsub,henter⟩ := h.entry hstep.radius ho hu
    refine ⟨V,hV,hsub,?_⟩
    intro y hy t ht
    obtain ⟨s,b,hs,hh⟩ := henter y hy
    rcases le_or_gt t b with he|he
    · exact hh.stays t ⟨ht,he⟩
    exact hh.extend he.le (hstep.confined hs _ (sub_nonneg.mpr he.le))
  · obtain ⟨_,_,hstep⟩ := h.steps hn isOpen_univ (subset_univ _)
    obtain ⟨V,hV,hsub,henter⟩ := h.entry hstep.radius isOpen_univ (subset_univ _)
    refine ⟨V,hV,hsub,?_⟩
    intro y hy U ho hu
    obtain ⟨_,_,k⟩ := h.steps hn ho hu
    obtain ⟨s,b,hs,hh⟩ := henter y hy
    exact hh.eventually (hstep.approaches k hs)

theorem attracting {f : Field} {C : Orbit} (h : Attracting f C) :
    (∃ P d, FirstReturn f C P d ∧ d ∈ Ioo 0 1) ∧ Basin f C := by
  obtain ⟨-,γ,T,hγ,rfl,hn⟩ := h
  obtain ⟨η,P,hη,he,hl⟩ := traversal hγ
  have hp : logMultiplier f η P < 0 := by
    rw [hl]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hn hγ.1) hη.orbit.1
  obtain ⟨τ,ht⟩ := select_time hη.orbit hη.down
  have hd := Real.exp_lt_one_iff.mpr hp
  rw [← he]
  exact ⟨⟨_,_,hη.first ht hd.ne,Real.exp_pos _,hd⟩,hη.basin hp⟩

theorem reversed_twice (f : Field) : reverseField (reverseField f) = f := by
  simp [reverseField,negQuad]

theorem repelling {f : Field} {C : Orbit} (h : Repelling f C) :
    (∃ P d, FirstReturn f C P d ∧ 1 < d) ∧ Basin (reverseField f) C := by
  have hr : Repelling (reverseField (reverseField f)) C := by rwa [reversed_twice]
  refine ⟨?_,(attracting (of_reverse_repelling multiplier_isolation hr)).2⟩
  obtain ⟨-,γ,T,hγ,rfl,hn⟩ := h
  obtain ⟨η,P,hη,he,hl⟩ := traversal hγ
  have hp : 0 < logMultiplier f η P := by
    rw [hl]
    exact mul_pos (div_pos hn hγ.1) hη.orbit.1
  obtain ⟨τ,ht⟩ := select_time hη.orbit hη.down
  have hd := Real.one_lt_exp_iff.mpr hp
  rw [← he]
  exact ⟨_,_,hη.first ht hd.ne',hd⟩

end Stability
end PositiveCycles
