/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Cartesian
import Mathlib.Tactic.Linarith

/-! # A unique crossing of the positive horizontal section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open LocalFlow Examples.Turn Real

def path (s : ℝ) := flow song.field (s,0)

def Hit (s t : ℝ) : Prop :=
  t ∈ Ioo (0:ℝ) 8 ∧ 0 < (path s t).1 ∧ (path s t).2 = 0

variable {s t : ℝ} {γ : ℝ → Point}

theorem follows (h : Segment song.field.eval (s,0) 8 γ) (ht : t ∈ Icc (0:ℝ) 8) :
    path s t = γ t := by
  apply ((Arc.positive (by norm_num : (0:ℝ) ≤ 8)).mpr h).agree
  rwa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 8)]

theorem path_deriv (hs : s ∈ starts) (ht : t ∈ Ioo (0:ℝ) 8) :
    HasDerivAt (path s) (song.field.eval (path s t)) t := by
  obtain ⟨γ,h⟩ := segment hs
  rw [follows h (Ioo_subset_Icc_self ht)]
  apply (h.2 t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact follows h hu

theorem hit_iff (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ)
    (ht : t ∈ Ioo (0:ℝ) 8) : Hit s t ↔ θ γ t = 2*π := by
  rw [Hit,follows h (Ioo_subset_Icc_self ht)]
  exact ⟨fun hz => only_turn hs h (Ioo_subset_Ioc_self ht) hz.2.1 hz.2.2,
    fun he => ⟨ht,at_turn hs h (Ioo_subset_Icc_self ht) he⟩⟩

theorem unique_hit (hs : s ∈ starts) : ∃! t, Hit s t := by
  obtain ⟨γ,h⟩ := segment hs
  obtain ⟨t,ht,he⟩ := turn_exists hs h
  exact ⟨t,(hit_iff hs h ht).mpr he,fun u hu =>
    (angle_increasing hs h).injOn (Ioo_subset_Icc_self hu.1)
      (Ioo_subset_Icc_self ht) (((hit_iff hs h hu.1).mp hu).trans he.symm)⟩

open Classical in
def time (s : ℝ) := if h : s ∈ starts then (unique_hit h).choose else 0

def ret (s : ℝ) := (path s (time s)).1

theorem hit (hs : s ∈ starts) : Hit s (time s) := by
  rw [time,dite_eq_left hs]
  exact (unique_hit hs).choose_spec.1

theorem ret_pos (hs : s ∈ starts) : 0 < ret s := (hit hs).2.1

theorem endpoint (hs : s ∈ starts) : path s (time s) = (ret s,0) :=
  Prod.ext rfl (hit hs).2.2

theorem time_eq (hs : s ∈ starts) (ht : Hit s t) : t = time s :=
  (unique_hit hs).unique ht (hit hs)

theorem ret_bounds (hs : s ∈ starts) : ret s < 2*s ∧ ret s < 1/10^5 := by
  obtain ⟨γ,h⟩ := segment hs
  have ht := (hit hs).1
  have hm := (confinement hs h (Ioo_subset_Icc_self ht) ht.2.le).2
  rw [← follows h (Ioo_subset_Icc_self ht),endpoint hs,ρ,R] at hm
  dsimp at hm
  have h₁ : ret s < 2*s := by nlinarith [sq_pos_of_pos hs.1,hs.1]
  exact ⟨h₁,by linarith [hs.2]⟩

end Charts.Small
end PositiveCycles
