/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Symmetric
public import PositiveCycles.Examples.WholeTurn
public import PositiveCycles.Examples.Dulac
public import PositiveCycles.Examples.AnnularUnique
import Mathlib.Tactic.Linarith

/-! # Exhaustion in the whole plane for the two exact examples -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

theorem nest_p_unique : (Nest baseField p).Subsingleton := by
  intro S hs T ht
  by_contra hne
  obtain ⟨⟨x,y⟩,⟨⟨hx,hy⟩,ha,hd⟩,hm⟩ := Flux.maximum_of_sign hs.1.1 ht.1.1 ht.2.2
  change x ∈ S at hx
  change y ∈ T at hy
  have hxy : x ≠ y := fun he => Set.disjoint_left.mp (hs.1.1.disjoint ht.1.1 hne)
    hx (he.symm ▸ hy)
  obtain ⟨γ,hγ,hr,hg⟩ := hs.1.1.rebase hx
  obtain ⟨η,hη,hr',hh⟩ := ht.1.1.rebase hy
  subst x y
  exact Flux.max_contradiction_of_sign (S := S) (T := T) (γ := γ) (η := η) hg hh
    (fun t => hr ▸ mem_range_self t) (fun t => hr' ▸ mem_range_self t)
    (Strip.spin hs _ hx) (Strip.spin ht _ hy)
    (fun _ hk he => Strip.chord_divergence hs ht hx hy hk he) hxy ha hd hm

theorem nest_q_unique : (Nest baseField q).Subsingleton :=
  Symmetric.transfer (by norm_num [reflect,q,p]) nest_p_unique

theorem plane_exhaustion {S T : Orbit} (hs : S ∈ Nest baseField p) (ht : T ∈ Nest baseField q)
    (D : Orbit) (hd : LimitCycle baseField D) : D = S ∨ D = T := by
  obtain ⟨w, hw⟩ := enclosed hd.1
  rcases two_nests (f := baseField) (p := p) (q := q) (w := w)
    ⟨S,hs⟩ ⟨T,ht⟩ ⟨D,hd,hw⟩ fixed_points.2.2 with rfl | rfl
  · exact Or.inl (nest_p_unique ⟨hd,hw⟩ hs)
  · exact Or.inr (nest_q_unique ⟨hd,hw⟩ ht)

theorem eleven_cycles_direct :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle baseField S ∧ PositiveCycle baseField T ∧
      Repelling baseField S ∧ Attracting baseField T ∧
      Surrounds baseField S p ∧ Surrounds baseField T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle baseField D → D = S ∨ D = T := by
  obtain ⟨S,T,hne,hs,ht,hr,ha,hp,hq,hS,hT⟩ := eleven_pair
  exact ⟨S,T,hne,hs,ht,hr,ha,hp,hq,hS,hT,
    plane_exhaustion ⟨hs.1,hp⟩ ⟨ht.1,hq⟩⟩

theorem eleven_network_cycles_direct :
    ∃ S T : Orbit, S ≠ T ∧ PositiveCycle (massAction eleven) S ∧ PositiveCycle (massAction eleven) T ∧
      Repelling (massAction eleven) S ∧ Attracting (massAction eleven) T ∧
      Surrounds (massAction eleven) S p ∧ Surrounds (massAction eleven) T q ∧
      (∀ z ∈ S, Annulus z) ∧ (∀ z ∈ T, Annulus (reflect z)) ∧
      ∀ D : Orbit, LimitCycle (massAction eleven) D → D = S ∨ D = T := by
  rw [eleven_field]
  exact eleven_cycles_direct

theorem eight_cycles_direct :
    ∃ k : ℝ, ExactEight k ∧ ∃ S T : Orbit, S ≠ T ∧
      PositiveCycle (massAction (eight k)) S ∧ PositiveCycle (massAction (eight k)) T ∧
      Repelling (massAction (eight k)) S ∧ Attracting (massAction (eight k)) T ∧
      chart k p ≠ chart k q ∧ Surrounds (massAction (eight k)) S (chart k p) ∧
      Surrounds (massAction (eight k)) T (chart k q) ∧
      ∀ D : Orbit, LimitCycle (massAction (eight k)) D → D = S ∨ D = T := by
  obtain ⟨k,hk⟩ := eight_exact
  refine ⟨k,hk,?_⟩
  rw [hk.field]
  obtain ⟨S,T,hne,-,-,hs,ht,hp,hq,hS,hT,hall⟩ := eleven_cycles_direct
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
    exhaustive_image hf hg hall⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hk.positive z (hS z hz)).1
  · rintro _ ⟨z,hz,rfl⟩
    simpa only [reflect_twice] using (hk.positive _ (hT z hz)).2

end PositiveCycles.Examples
