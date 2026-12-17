/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Inverse

/-! # A common cut before both turns -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Lienard
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}

/-- Equal coefficients at a positive common level of the two increasing
branches. The right branch starts strictly beyond the damping zero. -/
structure Cut {C : ℝ} (L R : Wing C) (lo hi β u T : ℝ) : Prop where
  facing : Facing L R lo hi β
  after : β < u
  left : Climb L 0
  right : Climb R u
  first : T ∈ Ioc 0 (L.A L.M)
  second : T ∈ Ioc 0 (R.A R.M)
  same : left.k T = right.k T

namespace Facing
variable (d : Facing L R lo hi β)
include d

theorem left_branch : Climb L 0 :=
  ⟨left_mem_Icc.mpr L.bound.le,L.atA,d.left_strict,d.left⟩

theorem right_branch (hu : u ∈ Icc 0 R.M) (hb : β < u) (he : R.A u = 0) : Climb R u :=
  ⟨hu,he,d.right_strict.mono (Icc_subset_Icc_left hb.le),
    fun _ hr => d.right_up (Icc_subset_Icc_left hu.1 hr) (hb.trans_le hr.1)⟩

theorem cut_at (hr : r ∈ Ioc 0 L.M) (hs : s ∈ Ioc 0 R.M)
    (he : L.A r = R.A s) (hg : R.G s < L.G r) :
    ∃ u T, Cut L R lo hi β u T ∧ T < L.A r := by
  obtain ⟨u,hu,hu'⟩ := d.return_zero hs (he ▸ d.left_pos hr)
  have hu₀ := d.fold.trans hu.1
  have hu₁ : u ∈ Icc 0 R.M := ⟨hu₀.le,hu.2.le.trans hs.2⟩
  let p := d.left_branch
  let q := d.right_branch hu₁ hu.1 hu'
  have hs₁ : s ∈ Icc u R.M := ⟨hu.2.le,hs.2⟩
  have hl := Ioc_subset_Icc_self hr
  have h₁ := p.lift hl
  have h₂ := q.lift hs₁
  rw [← he] at h₂
  have hzero : p.k 0 < q.k 0 := by
    rw [Climb.k,Climb.k,p.start,q.start,Wing.k,L.atB,zero_div]
    exact R.k_pos ⟨hu₀,hu₁.2⟩ (q.pos _ (left_mem_Icc.mpr hu₁.2))
  have hend : q.k (L.A r) < p.k (L.A r) := by
    rw [Climb.k,Climb.k,p.undo hl,he,q.undo hs₁]
    exact d.k_order hr hs he hg
  have hc := (p.continuous.mono (Icc_subset_Icc_right h₁.2)).sub
    (q.continuous.mono (Icc_subset_Icc_right h₂.2))
  obtain ⟨T,hT,heq⟩ := intermediate_value_Ioo h₁.1 hc
    (show 0 ∈ Ioo (p.k 0 - q.k 0) (p.k (L.A r) - q.k (L.A r)) from
      ⟨sub_neg.mpr hzero,sub_pos.mpr hend⟩)
  exact ⟨u,T,⟨d,hu.1,p,q,⟨hT.1,hT.2.le.trans h₁.2⟩,⟨hT.1,hT.2.le.trans h₂.2⟩,
    sub_eq_zero.mp heq⟩,hT.2⟩

theorem cut (hx : Leg L l h x) (hz : Leg R l h z) :
    ∃ u T, Cut L R lo hi β u T ∧
      ∃ y ∈ Ioo l h, T < L.A (x y) ∧ T < R.A (z y) := by
  obtain ⟨y,hy,he,hg⟩ := d.meeting hx hz
  obtain ⟨u,T,hc,ht⟩ := d.cut_at (hx.inside y hy) (hz.inside y hy) he hg
  exact ⟨u,T,hc,y,hy,ht,ht.trans_eq he⟩

end Facing

end Comparison
end PositiveCycles
