/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Coordinates
public import PositiveCycles.Examples.Segments
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # The value of a solution at a specified signed time -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace LocalFlow

def Arc (G : Field) (x : Point) (t : ℝ) (γ : ℝ → Point) : Prop :=
  γ 0 = x ∧ ∀ s ∈ uIcc (0:ℝ) t, HasDerivAt γ (G.eval (γ s)) s

def ExistsAt (G : Field) (x : Point) (t : ℝ) := ∃ γ, Arc G x t γ

open Classical in
def flow (G : Field) (x : Point) (t : ℝ) :=
  if h : ExistsAt G x t then h.choose t else x

variable {G : Field} {x : Point} {s t : ℝ} {γ η : ℝ → Point}

theorem Arc.cont (h : Arc G x t γ) : ContinuousOn γ (uIcc 0 t) :=
  fun s hs => (h.2 s hs).continuousAt.continuousWithinAt

theorem Arc.eq (h : Arc G x t γ) (k : Arc G x t η) : EqOn γ η (uIcc 0 t) := by
  let U := γ '' uIcc 0 t ∪ η '' uIcc 0 t
  have hc : IsCompact U := (isCompact_uIcc.image_of_continuousOn h.cont).union
    (isCompact_uIcc.image_of_continuousOn k.cont)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    G.smooth.locallyLipschitz.locallyLipschitzOn
  have hm (a : ℝ) (ha : a ∈ uIcc 0 t) : γ a ∈ U ∧ η a ∈ U :=
    ⟨Or.inl (mem_image_of_mem γ ha),Or.inr (mem_image_of_mem η ha)⟩
  have hc₁ := h.cont
  have hc₂ := k.cont
  obtain ⟨h₀,hd⟩ := h
  obtain ⟨k₀,kd⟩ := k
  rcases le_total 0 t with ht|ht
  · rw [uIcc_of_le ht] at hm hc₁ hc₂ hd kd ⊢
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => G.eval) (s := fun _ => U)
      (fun _ _ => hL) hc₁ (fun a ha => (hd a (Ico_subset_Icc_self ha)).hasDerivWithinAt)
      (fun a ha => (hm a (Ico_subset_Icc_self ha)).1) hc₂
      (fun a ha => (kd a (Ico_subset_Icc_self ha)).hasDerivWithinAt)
      (fun a ha => (hm a (Ico_subset_Icc_self ha)).2) (h₀.trans k₀.symm)
  · rw [uIcc_of_ge ht] at hm hc₁ hc₂ hd kd ⊢
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => G.eval) (s := fun _ => U)
      (fun _ _ => hL) hc₁ (fun a ha => (hd a (Ioc_subset_Icc_self ha)).hasDerivWithinAt)
      (fun a ha => (hm a (Ioc_subset_Icc_self ha)).1) hc₂
      (fun a ha => (kd a (Ioc_subset_Icc_self ha)).hasDerivWithinAt)
      (fun a ha => (hm a (Ioc_subset_Icc_self ha)).2) (h₀.trans k₀.symm)

theorem Arc.value (h : Arc G x t γ) : flow G x t = γ t := by
  have he : ExistsAt G x t := ⟨γ,h⟩
  rw [flow,dite_eq_left he]
  exact Arc.eq he.choose_spec h right_mem_uIcc

theorem Arc.agree (h : Arc G x t γ) : EqOn (flow G x) γ (uIcc 0 t) := by
  intro s hs
  exact Arc.value (show Arc G x s γ from ⟨h.1,fun u hu => h.2 u (uIcc_subset_uIcc_left hs hu)⟩)

theorem Arc.positive (ht : 0 ≤ t) :
    Arc G x t γ ↔ Examples.Turn.Segment G.eval x t γ := by
  rw [Arc,uIcc_of_le ht]
  rfl

end LocalFlow
end PositiveCycles
