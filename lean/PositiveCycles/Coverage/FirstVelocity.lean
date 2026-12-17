/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Arc
public import PositiveCycles.Inputs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # First returns under constant changes of time

A positive rescaling of the velocity preserves the order of all hits.
Uniqueness of the differential equation through the earlier of two
proposed first returns then identifies the endpoint.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open LocalFlow

variable {f k : Field}

theorem first_scaled {x v : Point} {R s d a : ℝ} (ha : 0 < a)
    (h : ∀ z, k.eval z = a • f.eval z) (hr : FirstReturn f x v R s d) :
    FirstReturn k x v R s d := by
  obtain ⟨T,γ,hT,h₀,h₁,hb,hd,hn⟩ := hr
  refine ⟨T/a,fun t => γ (a*t),div_pos hT ha,by simpa using h₀,?_,hb,?_,?_⟩
  · change γ (a * (T/a)) = _
    rwa [mul_div_cancel₀ _ ha.ne']
  · intro t ht
    have ht' : a*t ∈ Icc (0:ℝ) T := ⟨mul_nonneg ha.le ht.1,
      by rw [mul_comm]; exact (le_div_iff₀ ha).mp ht.2⟩
    rw [h]
    simpa only [Function.comp_def, mul_one] using
      (hd _ ht').scomp t ((hasDerivAt_id' t).const_mul a)
  · intro t ht
    apply hn
    exact ⟨mul_pos ha ht.1, by rw [mul_comm]; exact (lt_div_iff₀ ha).mp ht.2⟩

theorem first_unique {x v : Point} {R s d e : ℝ} (hv : v ≠ 0)
    (hd : FirstReturn f x v R s d) (he : FirstReturn f x v R s e) : d = e := by
  obtain ⟨T,γ,hT,h₀,h₁,hb,hd,hn⟩ := hd
  obtain ⟨U,η,hU,k₀,k₁,kb,ke,kn⟩ := he
  have hγ := (Arc.positive hT.le).mpr
    (show Examples.Turn.Segment f.eval (SectionPoint x v s) T γ from ⟨h₀,hd⟩)
  have hη := (Arc.positive hU.le).mpr
    (show Examples.Turn.Segment f.eval (SectionPoint x v s) U η from ⟨k₀,ke⟩)
  have heq : T = U := by
    rcases lt_trichotomy T U with h | h | h
    · have ha : T ∈ uIcc (0:ℝ) U := by rw [uIcc_of_le hU.le]; exact ⟨hT.le,h.le⟩
      exact False.elim (kn T ⟨hT,h⟩ _ (abs_lt.mp hb)
        ((hη.agree ha).symm.trans (hγ.value.trans h₁)))
    · exact h
    · have ha : U ∈ uIcc (0:ℝ) T := by rw [uIcc_of_le hT.le]; exact ⟨hU.le,h.le⟩
      exact False.elim (hn U ⟨hU,h⟩ _ (abs_lt.mp kb)
        ((hγ.agree ha).symm.trans (hη.value.trans k₁)))
  subst U
  have hx : SectionPoint x v (s+d) = SectionPoint x v (s+e) :=
    h₁.symm.trans ((hγ.eq hη right_mem_uIcc).trans k₁)
  exact add_left_cancel (smul_left_injective ℝ hv (add_left_cancel hx))

end Coverage
end PositiveCycles
