/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Nests
public import PositiveCycles.PlaneBounds
public import PositiveCycles.Examples.ExactPairs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Reflection and the unrestricted count for the two exact examples

Only Zegeling's first distribution theorem is needed for this count.
The existence of the displayed pair itself has no such hypothesis.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

namespace Symmetric

variable {S T : Orbit}

theorem reflected (h : PeriodicOrbit baseField S) : PeriodicOrbit baseField (reflect '' S) := by
  obtain ⟨γ,T,hγ,rfl⟩ := h
  exact ⟨_, T, reverse_solution symmetric hγ, reverse_range γ T⟩

theorem cycle (h : LimitCycle baseField S) : LimitCycle baseField (reflect '' S) := by
  obtain ⟨hs,U,hu,hsu,hiso⟩ := h
  refine ⟨reflected hs, reflect '' U, reflection.isOpenMap U hu, image_mono hsu, ?_⟩
  intro D hd hdu
  have hD : PeriodicOrbit baseField (reflection.symm '' D) := reflected hd
  rw [reflection.image_symm] at hD
  have he := preimage_mono (f := reflection) hdu
  change reflection ⁻¹' D ⊆ reflection ⁻¹' (reflection '' U) at he
  rw [reflection.preimage_image] at he
  change D = reflection '' S
  rw [← hiso _ hD he, reflection.image_preimage]

theorem swap {x y : Point} (he : reflect x = y) (h : S ∈ Nest baseField x) :
    reflect '' S ∈ Nest baseField y := by
  rw [← he]
  exact ⟨cycle h.1, (symmetric x).trans h.2.1, inside_image reflection h.2.2⟩

theorem transfer {x y : Point} (he : reflect x = y) (h : (Nest baseField y).Subsingleton) :
    (Nest baseField x).Subsingleton := by
  intro S hs T ht
  exact (image_injective.mpr reflect_injective) (h (swap he hs) (swap he ht))

theorem both (one : PlaneBound) : (Nest baseField p).Subsingleton ∧ (Nest baseField q).Subsingleton := by
  rcases one baseField p q fixed_points.2.2 with h | h
  · exact ⟨h, transfer (by norm_num [reflect, p, q]) h⟩
  · exact ⟨transfer (by norm_num [reflect, p, q]) h, h⟩

theorem exhaustive (one : PlaneBound) (hs : S ∈ Nest baseField p) (ht : T ∈ Nest baseField q)
    (D : Orbit) (hd : LimitCycle baseField D) : D = S ∨ D = T := by
  obtain ⟨w, hw⟩ := enclosed hd.1
  rcases two_nests (f := baseField) (p := p) (q := q) (w := w)
    ⟨S,hs⟩ ⟨T,ht⟩ ⟨D,hd,hw⟩ fixed_points.2.2 with rfl | rfl
  · exact Or.inl ((both one).1 ⟨hd,hw⟩ hs)
  · exact Or.inr ((both one).2 ⟨hd,hw⟩ ht)

end Symmetric

theorem symmetric_count (one : PlaneBound) :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle (massAction eleven) S ∧ PositiveCycle (massAction eleven) T ∧
      Repelling (massAction eleven) S ∧ Attracting (massAction eleven) T ∧
      Surrounds (massAction eleven) S p ∧ Surrounds (massAction eleven) T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle (massAction eleven) D → D = S ∨ D = T := by
  rw [eleven_field]
  obtain ⟨S,T,hne,hs,ht,hr,ha,hp,hq,hS,hT⟩ := eleven_pair
  exact ⟨S,T,hne,hs,ht,hr,ha,hp,hq,hS,hT,
    Symmetric.exhaustive one ⟨hs.1,hp⟩ ⟨ht.1,hq⟩⟩

theorem eight_count (one : PlaneBound) :
    ∃ k : ℝ, ExactEight k ∧ ∃ S T : Orbit, S ≠ T ∧
      PositiveCycle (massAction (eight k)) S ∧ PositiveCycle (massAction (eight k)) T ∧
      Repelling (massAction (eight k)) S ∧ Attracting (massAction (eight k)) T ∧
      chart k p ≠ chart k q ∧ Surrounds (massAction (eight k)) S (chart k p) ∧
      Surrounds (massAction (eight k)) T (chart k q) ∧
      ∀ D : Orbit, LimitCycle (massAction (eight k)) D → D = S ∨ D = T := by
  obtain ⟨k,hk⟩ := eight_exact
  refine ⟨k,hk,?_⟩
  rw [hk.field]
  obtain ⟨S,T,hne,hs',ht',hs,ht,hp,hq,hS,hT⟩ := eleven_pair
  have hb := (parameter_bounds hk.parameter.1.le hk.parameter.2.1.le).1.ne'
  have hf := chart_carries hb hk.transport
  have hg := chart_carries_back hb hk.transport
  have htr : ∀ z, (eightField k).trace (chartHomeo hb z) = baseField.trace z :=
    trace_chart (by linarith [hk.parameter.1]) hb
  have hrep := repelling_image hf hg htr hs
  have hatt := attracting_image hf hg htr ht
  refine ⟨chart k '' S,chart k '' T,(image_injective.mpr hk.left_inv.injective).ne hne,
    ⟨hrep.1,?_⟩,⟨hatt.1,?_⟩,hrep,hatt,hk.left_inv.injective.ne fixed_points.2.2,
    chart_surrounds hb hk.transport hp,chart_surrounds hb hk.transport hq,
    exhaustive_image hf hg (Symmetric.exhaustive one ⟨hs'.1,hp⟩ ⟨ht'.1,hq⟩)⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hk.positive z (hS z hz)).1
  · rintro _ ⟨z,hz,rfl⟩
    simpa only [reflect_twice] using (hk.positive _ (hT z hz)).2

end PositiveCycles
