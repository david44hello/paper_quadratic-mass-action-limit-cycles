/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.FluxMaximum
public import PositiveCycles.Examples.TurnOrbit

/-! # Uniqueness of periodic images in the energy annulus -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

theorem annular_unique {S T : Orbit} (hs : PeriodicOrbit baseField S)
    (ht : PeriodicOrbit baseField T) (hS : S ⊆ K) (hT : T ⊆ K) : S = T := by
  by_contra hne
  obtain ⟨⟨x,y⟩,⟨⟨hx,hy⟩,ha,hd⟩,hm⟩ := Flux.maximum hs ht hS hT
  change x ∈ S at hx
  change y ∈ T at hy
  have hxy : x ≠ y := fun he => Set.disjoint_left.mp (hs.disjoint ht hne) hx (he.symm ▸ hy)
  obtain ⟨γ,hγ,hr,hg⟩ := hs.rebase hx
  obtain ⟨η,hη,hr',hh⟩ := ht.rebase hy
  subst x y
  exact Flux.max_contradiction (S := S) (T := T) (γ := γ) (η := η) hg hh (fun t => hr ▸ mem_range_self t)
    (fun t => hr' ▸ mem_range_self t) (hS hx) (hT hy) hxy ha hd hm

theorem single_annular_orbit : ∃! S : Orbit, PeriodicOrbit baseField S ∧ S ⊆ K := by
  obtain ⟨S,hs,hS⟩ := annulus_repeller
  exact ⟨S,⟨hs.1.1,hS⟩,fun _ h => annular_unique h.1 hs.1.1 h.2 hS⟩

end PositiveCycles.Examples
