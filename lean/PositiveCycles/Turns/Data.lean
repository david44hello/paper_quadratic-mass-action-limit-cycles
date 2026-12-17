/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Definitions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Common estimates on a strip of turns -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

structure Strip (k : ℝ → ℝ) (T M : ℝ) where
  pos : Positive k T M
  lower : T < M
  c : ℝ
  K : ℝ
  small : 0 < c
  large : 0 < K
  low : ∀ t ∈ Icc T M, c^2/2 + c*√(M-T) < k t
  high : ∀ t ∈ Icc T M, k t ≤ K

theorem strip (hk : Positive k T M) (ht : T < M) : Nonempty (Strip k T M) := by
  have hn := nonempty_Icc.mpr ht.le
  obtain ⟨x,hx,hl⟩ := isCompact_Icc.exists_isMinOn hn hk.1
  obtain ⟨y,hy,hu⟩ := isCompact_Icc.exists_isMaxOn hn hk.1
  have hc : Continuous (fun a : ℝ => a^2/2+a*√(M-T)) := by fun_prop
  have he := hc.continuousAt.eventually (gt_mem_nhds (show (0:ℝ)^2/2+0*√(M-T) < k x by
    simpa using hk.2 _ hx))
  obtain ⟨a,ha,ha'⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  exact ⟨⟨hk,ht,a,k y,ha',hk.2 _ hy,fun t h => lt_of_lt_of_le ha (hl h),fun t h => hu h⟩⟩

structure Wing (s : ℝ) (k : ℝ → ℝ) (T m : ℝ) (u : ℝ → ℝ) : Prop where
  sign : s = 1 ∨ s = -1
  length : T < m
  cont : ContinuousOn u (Icc T m)
  pos : ∀ t ∈ Ico T m, 0 < u t
  zero : u m = 0
  deriv : ∀ t ∈ Ioo T m, HasDerivAt (half u) (s*u t-k t) t

theorem Arc.up (h : Arc k T m u v) : Wing 1 k T m u :=
  ⟨Or.inl rfl,h.length,h.cu,h.pu,h.zu,fun t ht => by simpa using h.du t ht⟩

theorem Arc.down (h : Arc k T m u v) : Wing (-1) k T m v :=
  ⟨Or.inr rfl,h.length,h.cv,h.pv,h.zv,fun t ht => by simpa using h.dv t ht⟩

theorem arc (hu : Wing 1 k T m u) (hv : Wing (-1) k T m v) : Arc k T m u v :=
  ⟨hu.length,hu.cont,hv.cont,hu.pos,hv.pos,hu.zero,hv.zero,
    fun t ht => by simpa using hu.deriv t ht,fun t ht => by simpa using hv.deriv t ht⟩

theorem Wing.nonneg (h : Wing s k T m u) (ht : t ∈ Icc T m) : 0 ≤ u t := by
  rcases ht.2.eq_or_lt with rfl|hlt
  · exact h.zero.ge
  exact (h.pos _ ⟨ht.1,hlt⟩).le

theorem Wing.ch (h : Wing s k T m u) : ContinuousOn (half u) (Icc T m) :=
  (h.cont.pow 2).div_const _

theorem Wing.end_half (h : Wing s k T m u) : half u m = 0 := by simp [half,h.zero]

theorem half_le {x y : ℝ → ℝ} (hx : 0 ≤ x t) (hy : 0 ≤ y t) :
    half x t ≤ half y t ↔ x t ≤ y t := by
  unfold half
  rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),sq_le_sq₀ hx hy]

theorem dec {F : ℝ → ℝ} (hc : ContinuousOn F (Icc T m))
    (hd : ∀ x ∈ Ioo T m, ∃ d ≤ 0, HasDerivAt F d x) : AntitoneOn F (Icc T m) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d,_,h⟩ := hd x hx
    exact h.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d,hh,h⟩ := hd x hx
    rwa [h.deriv]

theorem inc {F : ℝ → ℝ} (hc : ContinuousOn F (Icc T m))
    (hd : ∀ x ∈ Ioo T m, ∃ d ≥ 0, HasDerivAt F d x) : MonotoneOn F (Icc T m) := by
  have hh : AntitoneOn (fun x => -F x) (Icc T m) := by
    apply dec hc.neg
    intro x hx
    obtain ⟨d,hd',he⟩ := hd x hx
    exact ⟨_,neg_nonpos.mpr hd',he.neg⟩
  exact fun _ hu _ hv h => neg_le_neg_iff.mp (hh hu hv h)

theorem backward_barrier {F : ℝ → ℝ} (hc : ContinuousOn F (Icc T m)) (he : 0 ≤ F m)
    (hd : ∀ x ∈ Ioo T m, F x < 0 → ∃ d ≤ 0, HasDerivAt F d x)
    (ht : t ∈ Icc T m) : 0 ≤ F t := by
  by_contra! hn
  have hk : IsCompact (Icc t m ∩ {x | 0 ≤ F x}) :=
    isCompact_Icc.of_isClosed_subset
      ((isClosed_Icc).isClosed_le continuousOn_const (hc.mono (Icc_subset_Icc ht.1 le_rfl)))
      (fun _ h => h.1)
  obtain ⟨r,⟨hr,hr'⟩,hle⟩ := hk.exists_isLeast ⟨m,right_mem_Icc.mpr ht.2,he⟩
  have hm : AntitoneOn F (Icc t r) := by
    apply dec (hc.mono (Icc_subset_Icc ht.1 hr.2))
    intro x hx
    have hlt : F x < 0 := lt_of_not_ge fun h =>
      hx.2.not_ge (hle ⟨⟨hx.1.le,hx.2.le.trans hr.2⟩,h⟩)
    exact hd x ⟨ht.1.trans_lt hx.1,hx.2.trans_le hr.2⟩ hlt
  exact hn.not_ge (le_trans hr' (hm (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1))

end Turns
end PositiveCycles
