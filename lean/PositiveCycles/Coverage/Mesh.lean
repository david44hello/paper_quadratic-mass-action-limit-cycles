/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-! # Limits of sign sampling on a finite mesh

The two polynomials below have strictly positive values at all samples.
One has two arbitrarily close roots and the other a double root.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

theorem missed_roots (S : Finset ℝ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ u v : ℝ, a < u ∧ u < v ∧ v < b ∧ v-u < ε ∧
      (∀ x ∈ S, 0 < (x-u)*(x-v) ∧ 0 < (x-u)^2) ∧
      (u-u)*(u-v) = 0 ∧ (v-u)*(v-v) = 0 ∧ (u-u)^2 = 0 ∧
      HasDerivAt (fun x => (x-u)^2) 0 u := by
  have hf : ∀ᶠ v in 𝓝 a, ∀ x ∈ S, a < x → v < x := by
    apply S.finite_toSet.eventually_all.mpr
    intro x _
    by_cases hx : a < x
    · exact (eventually_lt_nhds hx).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (hx h).elim)
  have hn := Ioo_mem_nhdsGT hab
  obtain ⟨v,hv,hx,he⟩ := ((eventually_mem_set.mpr hn).and
    ((hf.and (eventually_lt_nhds (lt_add_of_pos_right a hε))).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨u,hu,hv'⟩ := exists_between hv.1
  refine ⟨u,v,hu,hv',hv.2,by linarith,?_,by simp,by simp,by simp,?_⟩
  · intro x hm
    rcases le_or_gt x a with h|h
    · have hxu := sub_neg.mpr (h.trans_lt hu)
      exact ⟨mul_pos_of_neg_of_neg hxu (sub_neg.mpr (h.trans_lt hv.1)),
        sq_pos_of_ne_zero hxu.ne⟩
    · have hxu := sub_pos.mpr (hv'.trans (hx x hm h))
      exact ⟨mul_pos hxu (sub_pos.mpr (hx x hm h)),sq_pos_of_pos hxu⟩
  · simpa using! (((hasDerivAt_id' u).sub_const u).pow 2)

end Coverage
end PositiveCycles
