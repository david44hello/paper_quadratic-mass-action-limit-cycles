/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Coordinates
public import PositiveCycles.Cherkas.Side
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Disjoint periodic circuits in the Liénard coordinates -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

open Examples
variable {f : Field} {p q z : Point} {C : Orbit}

theorem circuit (h : Plane.Canonical f p q) (hc : C ∈ Nest f z) :
    Circuit (damp f) (force f) z.1 (chart f '' C) := by
  obtain ⟨⟨⟨γ,T,hγ,rfl⟩,_⟩,_,hi⟩ := hc
  have hg : PeriodicOrbit f (range γ) := ⟨γ,T,hγ,rfl⟩
  have hn (t : ℝ) := avoids h hg (mem_range_self t)
  let w (t : ℝ) := H f (γ t).1
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun t =>
    (H_deriv f (hn t)).continuousAt.comp (f := Prod.fst ∘ γ)
      (continuous_fst.comp hγ.continuous).continuousAt
  obtain ⟨S,hS,e,he⟩ := time_change hγ.1 hw (fun t => H_pos f (hn t))
    (hγ.2.1.comp fun a => H f a.1)
  refine ⟨fun t => chart f (γ (e t)),S,hS,?_,?_,fun t =>
    same_side h hg hi (w := γ (e t)) (mem_range_self (e t)),?_,?_⟩
  · intro t
    change chart f (γ (e (t+S))) = chart f (γ (e t))
    rw [(he t).1,hγ.2.1 (e t)]
  · change range (chart f ∘ γ ∘ e) = _
    rw [range_comp,e.surjective.range_comp]
  · intro t
    have hd := hγ.2.2.1 (e t)
    have hx := (vel_fst hd).comp t (he t).2
    have hy := (vel_snd hd).comp t (he t).2
    rw [first_eq h,mul_comm] at hx
    rw [mul_comm] at hy
    exact hx.prodMk (after_change (f := f) (x := fun s => (γ (e s)).1)
      (y := fun s => (γ (e s)).2) (hn (e t)) hx hy)
  · obtain ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,hne⟩ := varies hi
    exact ⟨e.symm s,e.symm t,by simpa only [chart,e.apply_symm_apply] using hne⟩

theorem two_of_pair (h : Plane.Canonical f p q) (hz : Equilibrium f z)
    (hp : PairPersists f z) : Two (damp f) (force f) z.1 := by
  obtain ⟨A,hA,B,hB,hn⟩ := Set.not_subsingleton_iff.mp (hp.self_of_nhds hz)
  refine ⟨_,_,circuit h hA,circuit h hB,disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have heq := chart_injective (avoids h hB.1.1 hy) he
  exact disjoint_left.mp (hA.1.1.disjoint hB.1.1 hn) hx (heq ▸ hy)

end Cherkas
end PositiveCycles
