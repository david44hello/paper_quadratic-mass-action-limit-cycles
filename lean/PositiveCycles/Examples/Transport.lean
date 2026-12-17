/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Dynamics
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Transport of complementary components and isolated periodic orbits -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

variable {S : Orbit} {z : Point} {F G : Field} {e : Point ≃ₜ Point}

/-- Plane homeomorphisms take bounded complementary components to bounded ones. -/
theorem inside_image (e : Point ≃ₜ Point) (h : Inside S z) : Inside (e '' S) (e z) := by
  obtain ⟨hz,r,hr⟩ := h
  refine ⟨fun he => hz ((e.injective.mem_set_image).mp he),?_⟩
  have he := e.image_connectedComponentIn (show z ∈ Sᶜ from hz)
  rw [e.image_compl] at he
  rw [← he]
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Point) r).exists_bound_of_continuousOn
    e.continuous.continuousOn
  refine ⟨M,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hM x (mem_closedBall_zero_iff.mpr (hr x hx))

def Carries (e : Point ≃ₜ Point) (F G : Field) : Prop :=
  ∀ γ T, PeriodicSolution F γ T → PeriodicSolution G (e ∘ γ) T

theorem periodic_image (h : Carries e F G) (hs : PeriodicOrbit F S) :
    PeriodicOrbit G (e '' S) := by
  obtain ⟨γ,T,hγ,rfl⟩ := hs
  exact ⟨_,_,h γ T hγ,range_comp e γ⟩

theorem cycle_image (h : Carries e F G) (h' : Carries e.symm G F) (hs : LimitCycle F S) :
    LimitCycle G (e '' S) := by
  obtain ⟨hp,U,hu,hS,his⟩ := hs
  refine ⟨periodic_image h hp,e '' U,e.isOpenMap U hu,image_mono hS,?_⟩
  intro D hd hdU
  have hD := periodic_image h' hd
  rw [e.image_symm] at hD
  have hDU := preimage_mono (f := e) hdU
  rw [e.preimage_image] at hDU
  rw [← his _ hD hDU, e.image_preimage]

theorem multiplier_image (ht : ∀ z, G.trace (e z) = F.trace z) (γ : ℝ → Point) (T : ℝ) :
    logMultiplier G (e ∘ γ) T = logMultiplier F γ T := by
  simp only [logMultiplier,Function.comp_apply,ht]

theorem repelling_image (h : Carries e F G) (h' : Carries e.symm G F)
    (ht : ∀ z, G.trace (e z) = F.trace z) (hs : Repelling F S) :
    Repelling G (e '' S) := by
  obtain ⟨hc,γ,T,hγ,rfl,hp⟩ := hs
  exact ⟨cycle_image h h' hc,_,_,h γ T hγ,range_comp e γ,
    hp.trans_eq (multiplier_image ht γ T).symm⟩

theorem attracting_image (h : Carries e F G) (h' : Carries e.symm G F)
    (ht : ∀ z, G.trace (e z) = F.trace z) (hs : Attracting F S) :
    Attracting G (e '' S) := by
  obtain ⟨hc,γ,T,hγ,rfl,hp⟩ := hs
  exact ⟨cycle_image h h' hc,_,_,h γ T hγ,range_comp e γ,(multiplier_image ht γ T).trans_lt hp⟩

theorem exhaustive_image {T : Orbit} (h : Carries e F G) (h' : Carries e.symm G F)
    (hall : ∀ D, LimitCycle F D → D = S ∨ D = T)
    (D : Orbit) (hd : LimitCycle G D) : D = e '' S ∨ D = e '' T := by
  have he := cycle_image h' h hd
  rw [e.image_symm] at he
  rcases hall _ he with hh|hh
  · left
    rw [← hh,e.image_preimage]
  · right
    rw [← hh,e.image_preimage]

end PositiveCycles.Examples
