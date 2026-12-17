/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Inclusion

/-! # Ordering the two boundaries by a single ray -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {C D : Orbit} {p q : Point} {f : Field}

theorem nested (hc : C ∈ Nest f p) (hd : D ∈ Nest f p) (hne : C ≠ D) :
    Within C D ∨ Within D C := by
  have hdis := hc.1.1.disjoint hd.1.1 hne
  obtain ⟨x,hx⟩ := hc.1.1.nonempty
  have hv : x-p ≠ 0 := sub_ne_zero.mpr fun e => hc.2.2.1 (e ▸ hx)
  obtain ⟨t,⟨ht,hy⟩,_⟩ := ray_unique hd.1.1 hd.2 hv
  rcases lt_trichotomy t 1 with h | h | h
  · have hi := star_inside hc.1.1 hc.2 hx (show t ∈ Ico (0:ℝ) 1 from ⟨ht.le,h⟩)
    exact Or.inr (inclusion hd.1.1 hc.1.1 (curve_inside hd.1.1 hdis.symm hy hi))
  · exact False.elim (Set.disjoint_left.mp hdis hx (by simpa [h] using hy))
  · have hi := star_inside hd.1.1 hd.2 hy (show t⁻¹ ∈ Ico (0:ℝ) 1 from
      ⟨(inv_pos.mpr ht).le, inv_lt_one_of_one_lt₀ h⟩)
    rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne', add_sub_cancel] at hi
    exact Or.inl (inclusion hc.1.1 hd.1.1 (curve_inside hc.1.1 hdis hx hi))

theorem alternatives (hc : LimitCycle f C) (hd : LimitCycle f D) (hn : C ≠ D) :
    Within C D ∨ Within D C ∨ Disjoint (InteriorOf C) (InteriorOf D) := by
  obtain ⟨p,hp⟩ := (unique_focus hc.1).1.exists
  obtain ⟨q,hq⟩ := (unique_focus hd.1).1.exists
  by_cases he : p = q
  · subst q
    exact (nested (f := f) (p := p) ⟨hc,hp⟩ ⟨hd,hq⟩ hn).imp_right Or.inl
  · exact Or.inr (Or.inr ((separate_iff (f := f) (p := p) (q := q) ⟨hc,hp⟩ ⟨hd,hq⟩).mpr he))

end Coverage
end PositiveCycles
