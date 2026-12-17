/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Equal primitive levels and a reversal of the coefficient order -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison Lienard

variable {C β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}
variable {B T : ℝ} {X Y Z : ℝ → ℝ}

/-- Only the dip in the primitive is assumed. The ratio comparison
will be made directly on matched levels. -/
structure Bend {C : ℝ} (L R : Wing C) (β : ℝ) : Prop where
  fold : 0 < β
  left : ∀ r ∈ Icc 0 L.M, 0 < L.D r
  right : ∀ r ∈ Icc 0 R.M, r ≠ β → 0 < (r-β)*R.D r

namespace Bend
variable (d : Bend L R β)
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

theorem left_strict : StrictMonoOn L.A (Icc 0 L.M) := by
  intro u hu v hv h
  have hs := Icc_subset_Icc hu.1 hv.2
  refine rise h (L.cA.mono hs) ?_
  intro t ht
  have ht' := hs (Ioo_subset_Icc_self ht)
  exact ⟨_,d.left _ ht',L.dA _ ht'⟩

theorem dip_strict : StrictAntiOn R.A (Icc 0 (min β R.M)) := by
  intro u hu v hv h
  obtain ⟨hβ,hv'⟩ := le_min_iff.mp hv.2
  have hs := Icc_subset_Icc hu.1 hv'
  refine fall h (R.cA.mono hs) ?_
  intro t ht
  have ht' := hs (Ioo_subset_Icc_self ht)
  exact ⟨_,d.right_down ht' (ht.2.trans_le hβ),R.dA _ ht'⟩

theorem right_strict : StrictMonoOn R.A (Icc β R.M) := by
  intro u hu v hv h
  have hs := Icc_subset_Icc (d.fold.le.trans hu.1) hv.2
  refine rise h (R.cA.mono hs) ?_
  intro t ht
  have ht' := hs (Ioo_subset_Icc_self ht)
  exact ⟨_,d.right_up ht' (hu.1.trans_lt ht.1),R.dA _ ht'⟩

theorem return_zero (hs : s ∈ Ioc 0 R.M) (ha : 0 < R.A s) :
    ∃ u ∈ Ioo β s, R.A u = 0 := by
  have hb : β < s := lt_of_not_ge (fun h => ha.not_ge (d.dip hs h).le)
  have hn := d.dip (r := β) ⟨d.fold,hb.le.trans hs.2⟩ le_rfl
  exact intermediate_value_Ioo hb.le (R.cA.mono (Icc_subset_Icc d.fold.le hs.2)) ⟨hn,ha⟩

theorem left_branch : Climb L 0 :=
  ⟨left_mem_Icc.mpr L.bound.le,L.atA,d.left_strict,d.left⟩

theorem right_branch (hu : u ∈ Icc 0 R.M) (hb : β < u) (he : R.A u = 0) : Climb R u :=
  ⟨hu,he,d.right_strict.mono (Icc_subset_Icc_left hb.le),
    fun _ hr => d.right_up (Icc_subset_Icc_left hu.1 hr) (hb.trans_le hr.1)⟩

end Bend

namespace Match

theorem dG (d : Climb W u) (ht : t ∈ Ioo 0 (W.A W.M)) :
    HasDerivAt (W.G ∘ d.inv) (d.k t) t := by
  have hr := d.sub (d.back.into (Ioo_subset_Icc_self ht))
  simpa only [Climb.k,Wing.k,div_eq_mul_inv] using (W.dG _ hr).comp t (d.inverse_deriv ht)

theorem ahead (p : Climb L 0) (q : Climb R u) (hu : 0 < u)
    (hr : r ∈ Ioc 0 L.M) (hs : s ∈ Icc u R.M)
    (he : L.A r = R.A s) (hg : R.G s < L.G r) :
    ∃ t ∈ Ioo 0 (L.A r), q.k t < p.k t := by
  have hl := p.lift (Ioc_subset_Icc_self hr)
  have hh := q.lift hs
  rw [← he] at hh
  have ht := p.zero.symm.trans_lt (p.strict (left_mem_Icc.mpr p.base.2)
    (Ioc_subset_Icc_self hr) hr.1)
  have hc {W : Wing C} {v : ℝ} (d : Climb W v) (hm : L.A r ≤ W.A W.M) :
      ContinuousOn (W.G ∘ d.inv) (Icc 0 (L.A r)) :=
    (W.cG.comp d.back.cont (fun _ hb => d.sub (d.back.into hb))).mono (Icc_subset_Icc_right hm)
  by_contra! hn
  have hd : AntitoneOn (fun t => L.G (p.inv t) - R.G (q.inv t)) (Icc 0 (L.A r)) := by
    refine Turns.dec ((hc p hl.2).sub (hc q hh.2)) ?_
    intro t ht'
    exact ⟨_,sub_nonpos.mpr (hn t ht'),(dG p ⟨ht'.1,ht'.2.trans_le hl.2⟩).sub
      (dG q ⟨ht'.1,ht'.2.trans_le hh.2⟩)⟩
  have h := hd (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  dsimp only at h
  rw [p.undo (Ioc_subset_Icc_self hr),he,q.undo hs,p.start,q.start,L.atG] at h
  have hm := R.G_rises (left_mem_Icc.mpr R.bound.le) q.base hu
  rw [R.atG] at hm
  linarith only [h,hm,hg]

end Match

end InvariantBranch
end PositiveCycles
