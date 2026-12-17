/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Radial
import Mathlib.Tactic.Ring

/-! # A meeting of equal primitive with unequal potentials -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Lienard

variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}

namespace Facing

variable (d : Facing L R lo hi β)
include d

theorem left_pos (hr : r ∈ Ioc 0 L.M) : 0 < L.A r := by
  have hs : Icc 0 r ⊆ Icc 0 L.M := Icc_subset_Icc_right hr.2
  refine L.atA.symm.trans_lt (rise hr.1 (L.cA.mono hs) ?_)
  intro y hy
  exact ⟨_,d.left _ (hs (Ioo_subset_Icc_self hy)),L.dA _ (hs (Ioo_subset_Icc_self hy))⟩

theorem right_down (hr : r ∈ Icc 0 R.M) (h : r < β) : R.D r < 0 :=
  neg_of_mul_pos_right (d.right _ hr h.ne) (sub_neg.mpr h).le

theorem right_up (hr : r ∈ Icc 0 R.M) (h : β < r) : 0 < R.D r :=
  pos_of_mul_pos_right (d.right _ hr h.ne') (sub_pos.mpr h).le

theorem dip (hr : r ∈ Ioc 0 R.M) (h : r ≤ β) : R.A r < 0 := by
  have hs : Icc 0 r ⊆ Icc 0 R.M := Icc_subset_Icc_right hr.2
  refine (fall hr.1 (R.cA.mono hs) ?_).trans_eq R.atA
  intro y hy
  have hy' := hs (Ioo_subset_Icc_self hy)
  exact ⟨_,d.right_down hy' (hy.2.trans_le h),R.dA _ hy'⟩

theorem near_end (hx : Leg L l h x) (hz : Leg R l h z) :
    ∀ᶠ y in 𝓝[<] h, R.A (z y) - L.A (x y) < 0 := by
  have hl := hx.length
  have ht : 𝓝[<] h ≤ 𝓝[Icc l h] h :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hl) Ioo_subset_Icc_self))
  have he := (hz.cont h (right_mem_Icc.mpr hl.le)).tendsto.mono_left ht
  rw [hz.finish] at he
  filter_upwards [he.eventually (gt_mem_nhds d.fold),Ioo_mem_nhdsLT hl] with y hy hy'
  exact sub_neg.mpr ((d.dip (hz.inside _ hy') (le_of_lt hy)).trans
    (d.left_pos (hx.inside _ hy')))

theorem meeting (hx : Leg L l h x) (hz : Leg R l h z) :
    ∃ y ∈ Ioo l h, L.A (x y) = R.A (z y) ∧ R.G (z y) < L.G (x y) := by
  let F := fun y => L.G (x y) - R.G (z y)
  let dF := fun y => R.A (z y) - L.A (x y)
  have hc : ContinuousOn F (Icc l h) :=
    (L.cG.comp hx.cont hx.maps).sub (R.cG.comp hz.cont hz.maps)
  have hd (y) (hy : y ∈ Ioo l h) : HasDerivAt F (dF y) y := by
    convert! (hx.change y hy).sub (hz.change y hy) using 1
    unfold dF
    ring
  obtain ⟨y,hy,he,hp⟩ := Balance.peak hx.length hc hd
    (by simp [F,hx.start,hz.start,L.atG,R.atG]) (by simp [F,hx.finish,hz.finish,L.atG,R.atG])
    (Or.inr (d.near_end hx hz))
  exact ⟨y,hy,(sub_eq_zero.mp he).symm,sub_pos.mp hp⟩

end Facing

end Comparison
end PositiveCycles
