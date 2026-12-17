/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Weight
import Mathlib.Topology.Instances.Real.Lemmas

/-! # An isolating neighborhood defined through weighted minima -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Isolation

open Set Filter Topology

def lift (F : Field) (γ : ℝ → Point) (T t : ℝ) : Point × ℝ :=
  (γ t,weight F γ T t)

def cost (p : Point × ℝ) (y : Point) := p.2 * square (y-p.1)

def neighborhood (F : Field) (a : ℝ) (S : Set (Point × ℝ)) : Set Point :=
  {y | ∀ p ∈ S, gap F a p.1 y ≠ 0 ∨ ∃ q ∈ S, cost q y < cost p y}

variable {F : Field} {γ : ℝ → Point} {T a : ℝ} {S : Set (Point × ℝ)}

theorem compact_lift (h : PeriodicSolution F γ T) : IsCompact (range (lift F γ T)) := by
  have hc : Continuous (weight F γ T) :=
    continuous_iff_continuousAt.mpr fun t => (weight_deriv h t).continuousAt
  have hp : Function.Periodic (lift F γ T) T := by
    intro t
    exact Prod.ext (h.2.1 t) (periodic_weight h t)
  exact hp.compact_of_continuous h.1.ne' (h.continuous.prodMk hc)

theorem open_neighborhood (F : Field) (a : ℝ) (hs : IsCompact S) :
    IsOpen (neighborhood F a S) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  apply hs.eventually_forall_of_forall_eventually (x₀ := y)
    (P := fun z p => gap F a p.1 z ≠ 0 ∨ ∃ q ∈ S, cost q z < cost p z)
  intro p hp
  rcases hy p hp with h|⟨q,hq,h⟩
  · have hh : Continuous (fun z : Point × (Point × ℝ) => (z.2.1,z.1)) := by fun_prop
    have hc := ((gap_continuous F a).comp hh).continuousAt (x := (y,p))
    filter_upwards [hc.eventually (compl_singleton_mem_nhds h)] with z hz
    exact Or.inl hz
  · have hc : Continuous (fun z : Point × (Point × ℝ) => cost z.2 z.1 - cost q z.1) := by
      unfold cost square inner₂
      fun_prop
    have hh := hc.continuousAt (x := (y,p))
    filter_upwards [hh.eventually (lt_mem_nhds (sub_pos.mpr h))] with z hz
    exact Or.inr ⟨q,hq,sub_pos.mp hz⟩

theorem covered (h : PeriodicSolution F γ T) (ha : a ≠ 0) :
    range γ ⊆ neighborhood F a (range (lift F γ T)) := by
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  by_cases he : γ s = γ t
  · have ho : PeriodicOrbit F (range γ) := ⟨γ,T,h,rfl⟩
    left
    rw [he]
    exact gap_diag F ha (ho.regular (mem_range_self t))
  · right
    refine ⟨_,mem_range_self s,?_⟩
    have hh := mul_pos (weight_pos h t) (square_pos (sub_ne_zero.mpr he))
    simpa only [cost,lift,sub_self,show square (0 : Point) = 0 by simp [square,inner₂],mul_zero]
      using hh

theorem min_pair (h : PeriodicSolution F γ T) {D : Orbit} (hd : PeriodicOrbit F D)
    (hu : D ⊆ neighborhood F a (range (lift F γ T))) :
    ∃ t y, y ∈ D ∧ gap F a (γ t) y ≠ 0 ∧
      ∀ s z, z ∈ D → cost (lift F γ T t) y ≤ cost (lift F γ T s) z := by
  have hc : Continuous fun z : (Point × ℝ) × Point => cost z.1 z.2 := by
    unfold cost square inner₂
    fun_prop
  obtain ⟨⟨p,y⟩,⟨hp,hy⟩,hm⟩ := ((compact_lift h).prod hd.compact).exists_isMinOn
    ((range_nonempty _).prod hd.nonempty) hc.continuousOn
  rcases hu hy p hp with hg|⟨q,hq,hq'⟩
  · obtain ⟨t,rfl⟩ := hp
    exact ⟨t,y,hy,hg,fun s z hz => hm (show (lift F γ T s,z) ∈ range (lift F γ T) ×ˢ D from
      ⟨mem_range_self _,hz⟩)⟩
  · exact False.elim (hq'.not_ge (hm (show (q,y) ∈ range (lift F γ T) ×ˢ D from ⟨hq,hy⟩)))

end Isolation

end PositiveCycles.Examples
