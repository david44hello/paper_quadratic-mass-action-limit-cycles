/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # The least positive section hit of a periodic image must return to itself -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

open LocalFlow

variable {C : Orbit} {s : ℝ}

theorem hit_back (hc : PeriodicOrbit song.field C) (hs : s ∈ starts)
    (he : (ret s,0) ∈ C) : (s,0) ∈ C := by
  obtain ⟨γ,h⟩ := segment hs
  have ht := (hit hs).1.1
  have hh := Section.flow_mem hc he (-time s)
  rw [from_endpoint hs h ⟨le_rfl,neg_nonpos.mpr ht.le⟩,neg_add_cancel,h.1] at hh
  exact hh

theorem fixed_minimum (hc : PeriodicOrbit song.field C) (hs : s ∈ starts)
    (he : (s,0) ∈ C) (hm : ∀ b, 0 < b → (b,0) ∈ C → s ≤ b) : ret s = s := by
  have hn := hm _ (ret_pos hs) (next_hit hs hc he)
  by_contra hne
  have hlt := hn.lt_of_ne (Ne.symm hne)
  have ha : s/3 ∈ starts := ⟨by linarith [hs.1],by linarith [hs.1,hs.2]⟩
  have hab : s/3 < s := by linarith [hs.1]
  have hlo : ret (s/3) < s := by linarith [(ret_bounds ha).1,hs.1]
  have hsub : Icc (s/3) s ⊆ starts := ordConnected_Ioo.out ha hs
  obtain ⟨b,hb,hbe⟩ := intermediate_value_Ioo hab.le (return_cont.mono hsub)
    (show s ∈ Ioo (ret (s/3)) (ret s) from ⟨hlo,hlt⟩)
  have hbs := hsub (Ioo_subset_Icc_self hb)
  exact hb.2.not_ge (hm b hbs.1 (hit_back hc hbs (by rwa [hbe])))

theorem fixed_of_mem (hc : PeriodicOrbit song.field C) (hs : s ∈ starts)
    (he : (s,0) ∈ C) : displacement s = 0 := by
  have hk : IsCompact (Icc 0 s ∩ (fun b => (b,(0:ℝ))) ⁻¹' C) :=
    isCompact_Icc.inter_right (hc.compact.isClosed.preimage (by fun_prop))
  obtain ⟨b,⟨hb,hbC⟩,hmin⟩ := hk.exists_isLeast ⟨s,right_mem_Icc.mpr hs.1.le,he⟩
  change (b,(0:ℝ)) ∈ C at hbC
  have hp : 0 < b := hb.1.lt_of_ne fun hz => hc.regular hbC (by
    rw [← hz,Small.field]; simp [P,Q])
  have hbs : b ∈ starts := ⟨hp,hb.2.trans_lt hs.2⟩
  have hm (t) (ht : 0 < t) (htC : (t,0) ∈ C) : b ≤ t := by
    rcases le_total t s with h|h
    · exact hmin ⟨⟨ht.le,h⟩,htC⟩
    · exact hb.2.trans h
  have hf := fixed_minimum hc hbs hbC hm
  obtain ⟨D,hd,hh⟩ := periodic_at hbs hf
  have hcd : C = D := by
    by_contra hne
    exact disjoint_left.mp (hc.disjoint hd hne) hbC ((hh _ hbs).mpr rfl)
  rw [hcd] at he
  exact sub_eq_zero.mpr (((hh _ hs).mp he).symm ▸ hf)

end Charts.Local
end PositiveCycles
