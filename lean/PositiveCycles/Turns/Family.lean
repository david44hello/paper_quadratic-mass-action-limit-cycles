/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Gap
public import PositiveCycles.Turns.Restore
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Continuous, strictly ordered values at the cut -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

open Strip
variable {n : ℝ}

def cut (T : ℝ) (u : ℝ → ℝ → ℝ) (m : ℝ) := half (u m) T

structure Family (k : ℝ → ℝ) (T M : ℝ) extends Strip k T M where
  up : ℝ → ℝ → ℝ
  down : ℝ → ℝ → ℝ
  curve : ∀ m ∈ Ioc T M, Arc k T m (up m) (down m)

theorem family (hk : Positive k T M) (ht : T < M) : Nonempty (Family k T M) := by
  obtain ⟨d⟩ := strip hk ht
  have he (m : ℝ) : ∃ u v, m ∈ Ioc T M → Arc k T m u v := by
    by_cases hm : m ∈ Ioc T M
    · obtain ⟨u,hu⟩ := exist_wing d (s := 1) (Or.inl rfl) hm.1 hm.2
      obtain ⟨v,hv⟩ := exist_wing d (s := -1) (Or.inr rfl) hm.1 hm.2
      exact ⟨u,v,fun _ => arc hu hv⟩
    exact ⟨0,0,fun h => (hm h).elim⟩
  choose U V h using he
  exact ⟨⟨d,U,V,h⟩⟩

variable (d : Strip k T M) {A : ℝ → ℝ → ℝ}
  (ha : ∀ m ∈ Ioc T M, Wing s k T m (A m))
include d ha in
theorem cut_strict : StrictMonoOn (cut T A) (Ioc T M) := by
  intro m hm n hn h
  exact sub_pos.mp (gap_pos d (ha _ hm) (ha _ hn) h hn.2 (left_mem_Icc.mpr hm.1.le))

include d ha in
theorem cut_le (hm : m ∈ Ioc T M) (hn : n ∈ Ioc T M) (h : m ≤ n) :
    dist (cut T A n) (cut T A m) ≤ weight d.c M T * dist (B k T M n) (B k T M m) := by
  have hl := (cut_strict d ha).monotoneOn hm hn h
  have hr := d.incB.monotoneOn (Ioc_subset_Icc_self hm) (Ioc_subset_Icc_self hn) h
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr hr)]
  have he := (sandwich d (ha _ hm) (ha _ hn) h hn.2 (left_mem_Icc.mpr hm.1.le)).1
  rw [div_le_iff₀ (weight_pos _ _ _),mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (weight_mono d.small hn.2 T) (sub_nonneg.mpr hr))

include d ha in
theorem cut_cont : ContinuousOn (cut T A) (Ioc T M) := by
  intro m hm
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hw := weight_pos d.c M T
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousWithinAt_iff.mp (d.cb m (Ioc_subset_Icc_self hm))
    (ε / weight d.c M T) (div_pos hε hw)
  refine ⟨δ,hδ,?_⟩
  intro n hn h
  have hh := (lt_div_iff₀ hw).mp (hb (Ioc_subset_Icc_self hn) h)
  rw [mul_comm] at hh
  apply lt_of_le_of_lt _ hh
  rcases le_total m n with h'|h'
  · exact cut_le d ha hm hn h'
  rw [dist_comm,dist_comm (B k T M n)]
  exact cut_le d ha hn hm h'

namespace Family
variable (F : Family k T M)

def u0 := cut T F.up
def v0 := cut T F.down

theorem mono_u : StrictMonoOn F.u0 (Ioc T M) :=
  cut_strict F.toStrip (s := 1) (fun _ h => (F.curve _ h).up)

theorem mono_v : StrictMonoOn F.v0 (Ioc T M) :=
  cut_strict F.toStrip (s := -1) (fun _ h => (F.curve _ h).down)

theorem cu : ContinuousOn F.u0 (Ioc T M) :=
  cut_cont F.toStrip (s := 1) (fun _ h => (F.curve _ h).up)

theorem cv : ContinuousOn F.v0 (Ioc T M) :=
  cut_cont F.toStrip (s := -1) (fun _ h => (F.curve _ h).down)

theorem agrees (h : Arc k T m u v) (hm : m ≤ M) :
    F.u0 m = half u T ∧ F.v0 m = half v T :=
  ⟨unique_half F.toStrip hm (F.curve _ ⟨h.length,hm⟩).up h.up (left_mem_Icc.mpr h.length.le),
    unique_half F.toStrip hm (F.curve _ ⟨h.length,hm⟩).down h.down (left_mem_Icc.mpr h.length.le)⟩

end Family

end Turns
end PositiveCycles
