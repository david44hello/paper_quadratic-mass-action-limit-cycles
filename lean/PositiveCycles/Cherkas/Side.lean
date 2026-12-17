/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Roots
public import PositiveCycles.Geometry
public import PositiveCycles.Crossings
public import PositiveCycles.Examples.Multiplier
import Mathlib.Tactic.Linarith

/-! # Each surrounding orbit stays on the half-line of its focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

open Examples

variable {f : Field} {p q z : Point} {C : Orbit}

theorem avoids (h : Plane.Canonical f p q) (hc : PeriodicOrbit f C) (hz : z ∈ C) :
    z.1 ≠ 0 := by
  obtain ⟨γ,T,hγ,rfl⟩ := hc
  obtain ⟨s,rfl⟩ := hz
  have hd (t : ℝ) : HasDerivAt (fun u => (γ u).1) (1+(γ t).1*(γ t).2) t := by
    rw [← first_eq h]
    exact vel_fst (hγ.2.2.1 t)
  intro he
  obtain ⟨⟨t,ht,hh⟩,_⟩ := Slices.both_signs (continuous_fst.comp hγ.continuous)
    (hγ.2.1.comp Prod.fst) hγ.1 he hd (by intro t ht; change (γ t).1 = 0 at ht; simp [ht])
  change (γ t).1 = 0 at ht
  norm_num [ht] at hh

theorem same_side (h : Plane.Canonical f p q) (hc : PeriodicOrbit f C) (hi : Inside C z)
    {w : Point} (hw : w ∈ C) : 0 < z.1*w.1 := by
  obtain ⟨s,_,hs⟩ := hi.hit (0,1) (by simp)
  let A := z + s • ((0,1) : Point)
  have ha : A.1 = z.1 := by simp [A]
  have hm : 0 < z.1*A.1 := by rw [← ha]; exact mul_self_pos.mpr (avoids h hc hs)
  by_contra! hn
  have ht : IsPreconnected C := by
    obtain ⟨γ,T,hγ,rfl⟩ := hc
    exact isPreconnected_range hγ.continuous
  obtain ⟨a,ha',hz⟩ := ht.intermediate_value hw hs
    (show Continuous (fun u : Point => z.1*u.1) by fun_prop).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hn,hm.le⟩)
  exact mul_ne_zero (left_ne_zero_of_mul hm.ne') (avoids h hc ha') hz

theorem varies (hi : Inside C z) : ∃ x ∈ C, ∃ y ∈ C, x.1 ≠ y.1 := by
  obtain ⟨s,hs,hx⟩ := hi.hit (-1,0) (by simp)
  obtain ⟨t,ht,hy⟩ := hi.hit (1,0) (by simp)
  have hp := hs.lt_of_ne (fun he => hi.1 (by simpa [← he] using hx))
  refine ⟨_,hx,_,hy,?_⟩
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  linarith

end Cherkas
end PositiveCycles
