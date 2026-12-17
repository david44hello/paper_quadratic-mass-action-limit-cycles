/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Turn
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.ByContra

/-! # Cutting both branches at the same horizontal coordinate -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

namespace Arc

variable {L : Side} (f : Arc L) {t k : ℝ}

/-- The signed derivative has to reverse sign. Otherwise K would be
nondecreasing with equal endpoint values and positive initial derivative. -/
theorem positive_Q : ∃ t ∈ Ioo f.a f.b, 0 < L.σ * f.Q t := by
  by_contra! h
  have hm : MonotoneOn f.K (Icc f.a f.b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -(f.r t * (L.σ * f.Q t)))
      (convex_Icc _ _) f.cK
    · exact fun t ht => (f.dK (interior_subset ht)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (f.speed t).le (h t ht))
  have ha := left_mem_Icc.mpr f.length.le
  have hb := right_mem_Icc.mpr f.length.le
  have he : EqOn (fun _ => (0:ℝ)) f.K (Icc f.a f.b) := by
    intro s hs
    exact le_antisymm (f.K_start ▸ hm ha hs hs.1) (f.K_finish ▸ hm hs hb hs.2)
  have hd := (f.dK ha).hasDerivWithinAt.congr he (by exact f.K_start.symm)
  have heq := (uniqueDiffOn_Icc f.length _ ha).eq_deriv _ hd
    (hasDerivWithinAt_const _ _ (0:ℝ))
  exact (neg_pos.mpr (mul_neg_of_pos_of_neg (f.speed _) f.Q_start)).ne' heq

theorem cut_level : ∃ k ∈ Ioo 0 L.u, f.c = L.p k ∧ ∃ t ∈ Ioo f.a f.b, k < f.x t := by
  obtain ⟨t,ht,hq⟩ := f.positive_Q
  have hc : ContinuousOn (fun s => L.σ * f.Q s) (Icc f.a t) :=
    continuousOn_const.mul (f.cQ.mono (Icc_subset_Icc_right ht.2.le))
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.1.le hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨f.Q_start.le,hq.le⟩)
  change L.σ * f.Q s = 0 at he
  have hs' : s ∈ Ioo f.a f.b :=
    ⟨hs.1.lt_of_ne (fun hh => f.Q_start.ne (hh.symm ▸ he)),hs.2.trans_lt ht.2⟩
  have hx := f.strip _ hs'
  have hy := f.strip _ ht
  rw [Q,L.q_eq _ hx] at he
  have he' := (sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (σ_ne L))).resolve_right (L.pos _ hx).ne')).symm
  refine ⟨_,hx,he',t,ht,?_⟩
  rw [Q,he',L.q_eq _ hy,← mul_assoc,mul_sub] at hq
  exact (L.ordered_p.lt_iff_lt hx hy).mp (sub_pos.mp
    (pos_of_mul_pos_left hq (L.pos _ hy).le))

structure Cut (k : ℝ) where
  m : ℝ
  i : ℝ
  j : ℝ
  turn : f.Turn m
  early : i ∈ Ioo f.a m
  late : j ∈ Ioo m f.b
  low : f.x i = k
  high : f.x j = k

theorem cut (hk : 0 < k) (h : ∃ t ∈ Ioo f.a f.b, k < f.x t) : Nonempty (f.Cut k) := by
  obtain ⟨m,hm⟩ := f.turning
  obtain ⟨t,ht,hx⟩ := h
  have h₁ : f.x f.a < k := f.start ▸ hk
  have h₂ : f.x f.b < k := f.finish ▸ hk
  have hm' := hx.trans_le (hm.max (Ioo_subset_Icc_self ht))
  obtain ⟨i,hi,he⟩ := intermediate_value_Icc hm.time.1.le f.cx.continuousOn
    (show k ∈ Icc _ _ from ⟨h₁.le,hm'.le⟩)
  obtain ⟨j,hj,he'⟩ := intermediate_value_Icc' hm.time.2.le f.cx.continuousOn
    (show k ∈ Icc _ _ from ⟨h₂.le,hm'.le⟩)
  refine ⟨⟨m,i,j,hm,⟨hi.1.lt_of_ne ?_,hi.2.lt_of_ne ?_⟩,
    ⟨hj.1.lt_of_ne ?_,hj.2.lt_of_ne ?_⟩,he,he'⟩⟩
  · intro h; exact h₁.ne (h.symm ▸ he)
  · intro h; exact hm'.ne' (h ▸ he)
  · intro h; exact hm'.ne' (h.symm ▸ he')
  · intro h; exact h₂.ne (h ▸ he')

variable {f}
namespace Cut
variable (y : f.Cut k)

theorem span : y.i < y.j := y.early.2.trans y.late.1
theorem imem : y.i ∈ Ioo f.a f.b := ⟨y.early.1,y.span.trans y.late.2⟩
theorem jmem : y.j ∈ Ioo f.a f.b := ⟨y.early.1.trans y.span,y.late.2⟩
include y in
theorem active : k ∈ Ioo 0 L.u := y.low ▸ f.strip _ y.imem

theorem middle (ht : t ∈ Ioo y.i y.j) : k < f.x t := by
  rcases le_total t y.m with ha|ha
  · rw [← y.low]
    exact y.turn.up (Ioo_subset_Icc_self y.early)
      ⟨(y.early.1.trans ht.1).le,ha⟩ ht.1
  · rw [← y.high]
    exact y.turn.down ⟨ha,(ht.2.trans y.late.2).le⟩ (Ioo_subset_Icc_self y.late) ht.2

theorem before (ht : t ∈ Ico f.a y.i) : f.x t < k := by
  rw [← y.low]
  exact y.turn.up ⟨ht.1,(ht.2.trans y.early.2).le⟩ (Ioo_subset_Icc_self y.early) ht.2

theorem after (ht : t ∈ Ioc y.j f.b) : f.x t < k := by
  rw [← y.high]
  exact y.turn.down (Ioo_subset_Icc_self y.late) ⟨(y.late.1.trans ht.1).le,ht.2⟩ ht.1

theorem middle_iff (ht : t ∈ Icc f.a f.b) : k < f.x t ↔ t ∈ Ioo y.i y.j := by
  refine ⟨fun hx => ⟨?_,?_⟩,y.middle⟩
  · exact lt_of_not_ge fun h => (h.eq_or_lt.elim
      (fun he => hx.ne' (he ▸ y.low)) fun h' => hx.not_ge (y.before ⟨ht.1,h'⟩).le)
  · exact lt_of_not_ge fun h => (h.eq_or_lt.elim
      (fun he => hx.ne' (he ▸ y.high)) fun h' => hx.not_ge (y.after ⟨h',ht.2⟩).le)

theorem middle_sub : Icc y.i y.j ⊆ Icc f.a f.b :=
  Icc_subset_Icc y.early.1.le y.late.2.le

theorem mid_in (ht : t ∈ Icc y.i y.j) : t ∈ Ioo f.a f.b :=
  ⟨y.early.1.trans_le ht.1,ht.2.trans_lt y.late.2⟩

end Cut
end Arc

end Lienard
end PositiveCycles
