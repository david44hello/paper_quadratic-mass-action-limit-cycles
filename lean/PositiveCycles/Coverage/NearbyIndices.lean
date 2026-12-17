/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Remainder

/-! # The two index sums on fixed contours under perturbation

The compactness argument keeping zeros off the contours is independent
of the existence of any new periodic image.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open scoped Classical
open Triangle

variable {k f : Field} {C D : Orbit} {R : ℝ}

def UnitSum (k : Field) (C : Orbit) : Prop :=
  (∀ z ∈ C, ¬ Equilibrium k z) ∧ ∀ E : Finset Point,
    (∀ z, Equilibrium k z ↔ z ∈ E) → (∀ z ∈ E, k.det z ≠ 0) →
    (∑ p ∈ E.filter (Inside C), Real.sign (k.det p)) = 1

theorem unit_near (hc : PeriodicOrbit f C) : ∀ᶠ k in 𝓝 f, UnitSum k C := by
  obtain ⟨p,hp⟩ := (unique_focus hc).1.exists
  obtain ⟨γ,T,h⟩ := oriented_contour hc hp
  have hn : ∀ᶠ k in 𝓝 f, ∀ z ∈ C, ¬ Equilibrium k z := by
    apply hc.compact.eventually_forall_of_forall_eventually
    intro z hz
    exact (joint_field.continuousAt (x := (f,z))).eventually_ne (hc.regular hz)
  filter_upwards [hn, (contour_index h).2] with k hk hw
  refine ⟨hk, ?_⟩
  intro E hE hs
  rw [Finset.sum_filter]
  exact old_sum hc hp h hw hE hs

theorem contains_eventually (hc : PositiveCycle f C) : ∀ᶠ R in atTop, Contains R C := by
  filter_upwards [contour_bounded hc] with R hr
  intro z hz
  exact hz.elim (hr z) (fun hi => inside_triangle hi hr)

theorem picture_at (hk : Generic k) (hf : Faces k) (hc : UnitSum k C) (hd : UnitSum k D)
    (hdis : Disjoint {p | Inside C p} {p | Inside D p})
    (hr : 0 < R) (hC : Contains R C) (hD : Contains R D)
    (hb : ∀ p, Equilibrium k p → 0 ≤ p.1 → 0 ≤ p.2 → triangleInterior R p) :
    FourSimple k ∧ IndexPicture k C D R := by
  let E := hk.finite.toFinset
  have he (p) : Equilibrium k p ↔ p ∈ E := hk.finite.mem_toFinset.symm
  have hs (p) (hp : p ∈ E) := hk.simple p ((he p).mpr hp)
  have hreg := edge_regular hr hb
  obtain ⟨n,⟨hw,hn⟩,_⟩ := winding_le_one k R hr hf hreg
  have ht : (∑ p ∈ E.filter (triangleInterior R), Real.sign (k.det p)) = (n:ℝ) := by
    rw [Finset.sum_filter]
    exact (triangle_sum he hs hr hreg hw).symm
  have h₁ := hc.2 E he hs
  have h₂ := hd.2 E he hs
  obtain ⟨hneg, z, hz, ⟨hi, h₃, h₄⟩, hl⟩ := remainder_negative hC hD hdis h₁ h₂
    (ht.le.trans (by exact_mod_cast hn))
  have hfilter : E.filter (remainderRegion R C D) =
      E.filter (fun p => triangleInterior R p ∧ ¬Inside C p ∧ ¬Inside D p) := by
    ext p
    simp only [Finset.mem_filter, remainderRegion]
  rw [hfilter] at hneg
  have hz' := (he z).mpr hz
  have hzC : z ∉ C := fun h => hc.1 _ h hz'
  have hzD : z ∉ D := fun h => hd.1 _ h hz'
  have localSign (p) (hp : p ∈ E) := simple_index ((he p).mpr hp) (hs _ hp)
  have hzL := localSign z hz
  rw [Real.sign_of_neg hl] at hzL
  obtain ⟨hfour,hcard⟩ := four_real_zeros hk he hdis h₁ h₂ hz h₃ h₄
  obtain ⟨cc,cd⟩ := count_pair hcard hs h₁ h₂ hdis hz h₃ h₄
  exact ⟨hfour, hr, hreg, hC, hD, hb, E, n, he, hcard,
    fun p hp => ⟨hs p hp,localSign p hp⟩, hw, hn, ht, h₁, h₂, hneg,
    ⟨z,hz,hi,h₃,h₄,hzC,hzD,hl,hzL⟩, cc, cd, one_inside he hs h₁ cc, one_inside he hs h₂ cd⟩

end Coverage
end PositiveCycles
