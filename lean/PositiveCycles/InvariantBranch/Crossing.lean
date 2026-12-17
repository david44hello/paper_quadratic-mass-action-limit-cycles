/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Bend
public import PositiveCycles.InvariantBranch.Level
public import PositiveCycles.InvariantBranch.Tail
import Mathlib.Tactic.Linarith

/-! # A unique cut obtained from an ordered pair of matched levels -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison Lienard

variable {C β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}
variable {B T : ℝ} {X Y Z : ℝ → ℝ}

/-- A single crossing condition on the two increasing branches, together
with the compression inequality on the branch that has a dip. -/
structure Criterion {C : ℝ} (L R : Wing C) (β : ℝ) : Prop extends Bend L R β where
  cross : ∀ i ∈ Ioc 0 L.M, ∀ j ∈ Ioc β R.M, L.A i = R.A j →
    ∀ a ∈ Ioc 0 L.M, ∀ b ∈ Ioc β R.M, L.A a = R.A b →
      i < a → j < b → R.k j ≤ L.k i → R.k b < L.k a
  tail : ∀ q ∈ Ioc β R.M, R.A q = 0 →
    ∀ i ∈ Ioc q R.M, ∀ j ∈ Ioc q R.M, i < j →
      0 < R.A i → 0 < R.A j → R.k j / R.A j ≤ R.k i / R.A i

structure Junction {C : ℝ} (L R : Wing C) (β u T : ℝ) : Prop where
  facing : Criterion L R β
  after : β < u
  left : Climb L 0
  right : Climb R u
  first : T ∈ Ioc 0 (L.A L.M)
  second : T ∈ Ioc 0 (R.A R.M)
  same : left.k T = right.k T

namespace Criterion
variable (d : Criterion L R β)
include d

theorem cut_at (hr : r ∈ Ioc 0 L.M) (hs : s ∈ Ioc 0 R.M)
    (he : L.A r = R.A s) (hg : R.G s < L.G r) :
    ∃ u T, Junction L R β u T ∧ T < L.A r := by
  obtain ⟨u,hu,hu'⟩ := d.toBend.return_zero hs (he ▸ d.toBend.left_pos hr)
  have hu₀ := d.fold.trans hu.1
  have hu₁ : u ∈ Icc 0 R.M := ⟨hu₀.le,hu.2.le.trans hs.2⟩
  let p := d.toBend.left_branch
  let q := d.toBend.right_branch hu₁ hu.1 hu'
  have hs₁ : s ∈ Icc u R.M := ⟨hu.2.le,hs.2⟩
  have h₁ := p.lift (Ioc_subset_Icc_self hr)
  have h₂ := q.lift hs₁
  rw [← he] at h₂
  obtain ⟨t,ht,hend⟩ := Match.ahead p q hu₀ hr hs₁ he hg
  have hzero : p.k 0 < q.k 0 := by
    rw [Climb.k,Climb.k,p.start,q.start,Wing.k,L.atB,zero_div]
    exact R.k_pos ⟨hu₀,hu₁.2⟩ (q.pos _ (left_mem_Icc.mpr hu₁.2))
  have hc := (p.continuous.mono (Icc_subset_Icc_right (ht.2.le.trans h₁.2))).sub
    (q.continuous.mono (Icc_subset_Icc_right (ht.2.le.trans h₂.2)))
  obtain ⟨T,hT,heq⟩ := intermediate_value_Ioo ht.1.le hc
    (show 0 ∈ Ioo (p.k 0 - q.k 0) (p.k t - q.k t) from
      ⟨sub_neg.mpr hzero,sub_pos.mpr hend⟩)
  have hb := hT.2.trans ht.2
  exact ⟨u,T,⟨d,hu.1,p,q,⟨hT.1,hb.le.trans h₁.2⟩,⟨hT.1,hb.le.trans h₂.2⟩,
    sub_eq_zero.mp heq⟩,hb⟩

theorem cut (hx : Leg L l h x) (hz : Leg R l h z) :
    ∃ u T, Junction L R β u T ∧
      ∃ y ∈ Ioo l h, T < L.A (x y) ∧ T < R.A (z y) := by
  obtain ⟨y,hy,he,hg⟩ := d.toBend.meeting hx hz
  obtain ⟨u,T,hc,ht⟩ := d.cut_at (hx.inside y hy) (hz.inside y hy) he hg
  exact ⟨u,T,hc,y,hy,ht,ht.trans_eq he⟩

end Criterion

namespace Junction
variable (d : Junction L R β u T)
include d

theorem matched (hl : t ∈ Ioc 0 (L.A L.M)) (hr : t ∈ Ioc 0 (R.A R.M)) :
    L.A (d.left.inv t) = R.A (d.right.inv t) :=
  (d.left.apply (Ioc_subset_Icc_self hl)).trans (d.right.apply (Ioc_subset_Icc_self hr)).symm

theorem right_mem (ht : t ∈ Ioc 0 (R.A R.M)) : d.right.inv t ∈ Ioc β R.M :=
  ⟨d.after.trans (d.right.above ht),(d.right.inside ht).2⟩

theorem before (ht : t ∈ Ioo 0 T) : d.left.k t < d.right.k t := by
  have hl : t ∈ Ioc 0 (L.A L.M) := ⟨ht.1,ht.2.le.trans d.first.2⟩
  have hr : t ∈ Ioc 0 (R.A R.M) := ⟨ht.1,ht.2.le.trans d.second.2⟩
  by_contra! hn
  exact d.same.le.not_gt (d.facing.cross _ (d.left.inside hl) _ (d.right_mem hr)
    (d.matched hl hr) _ (d.left.inside d.first) _ (d.right_mem d.second)
    (d.matched d.first d.second)
    (d.left.inc (Ioc_subset_Icc_self hl) (Ioc_subset_Icc_self d.first) ht.2)
    (d.right.inc (Ioc_subset_Icc_self hr) (Ioc_subset_Icc_self d.second) ht.2) hn)

theorem after_lt (ht : T < t) (h₁ : t ≤ L.A L.M) (h₂ : t ≤ R.A R.M) :
    d.right.k t < d.left.k t := by
  have hl : t ∈ Ioc 0 (L.A L.M) := ⟨d.first.1.trans ht,h₁⟩
  have hr : t ∈ Ioc 0 (R.A R.M) := ⟨d.second.1.trans ht,h₂⟩
  exact d.facing.cross _ (d.left.inside d.first) _ (d.right_mem d.second)
    (d.matched d.first d.second) _ (d.left.inside hl) _ (d.right_mem hr)
    (d.matched hl hr)
    (d.left.inc (Ioc_subset_Icc_self d.first) (Ioc_subset_Icc_self hl) ht)
    (d.right.inc (Ioc_subset_Icc_self d.second) (Ioc_subset_Icc_self hr) ht) d.same.ge

theorem decreasing : AntitoneOn (fun t => d.right.k t / t) (Icc T (R.A R.M)) := by
  intro s hs t ht h
  rcases h.eq_or_lt with rfl|hst
  · exact le_rfl
  have hi : s ∈ Ioc 0 (R.A R.M) := ⟨d.second.1.trans_le hs.1,hs.2⟩
  have hj : t ∈ Ioc 0 (R.A R.M) := ⟨d.second.1.trans_le ht.1,ht.2⟩
  have hh := d.facing.tail _ ⟨d.after,d.right.base.2⟩ d.right.zero
    _ ⟨d.right.above hi,(d.right.inside hi).2⟩ _ ⟨d.right.above hj,(d.right.inside hj).2⟩
    (d.right.inc (Ioc_subset_Icc_self hi) (Ioc_subset_Icc_self hj) hst)
  rw [d.right.apply (Ioc_subset_Icc_self hi),d.right.apply (Ioc_subset_Icc_self hj)] at hh
  exact hh hi.1 hj.1

end Junction

end InvariantBranch
end PositiveCycles
