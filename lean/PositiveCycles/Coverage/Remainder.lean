/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.CountPair
import Mathlib.Tactic.Linarith

/-! # The region outside both contours has a negative index sum -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open scoped Classical

variable {k : Field} {E : Finset Point} {C D : Orbit} {R : ℝ}

def remainderRegion (R : ℝ) (C D : Orbit) (p : Point) :=
  triangleInterior R p ∧ ¬ Inside C p ∧ ¬ Inside D p

theorem partition_sum (hC : Contains R C) (hD : Contains R D)
    (hdis : Disjoint {p | Inside C p} {p | Inside D p})
    (E : Finset Point) (w : Point → ℝ) :
    (∑ p ∈ E.filter (triangleInterior R), w p) =
    (∑ p ∈ E.filter (Inside C), w p) + (∑ p ∈ E.filter (Inside D), w p) +
    (∑ p ∈ E.filter (remainderRegion R C D), w p) := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases hc : Inside C p
  · have hd : ¬Inside D p := fun h => Set.disjoint_left.mp hdis hc h
    simp [remainderRegion, hc, hd, hC p (.inr hc)]
  by_cases hd : Inside D p
  · simp [remainderRegion, hc, hd, hD p (.inr hd)]
  simp [remainderRegion, hc, hd]

theorem remainder_negative (hC : Contains R C) (hD : Contains R D)
    (hdis : Disjoint {p | Inside C p} {p | Inside D p})
    (hc : (∑ p ∈ E.filter (Inside C), Real.sign (k.det p)) = 1)
    (hd : (∑ p ∈ E.filter (Inside D), Real.sign (k.det p)) = 1)
    (hm : (∑ p ∈ E.filter (triangleInterior R), Real.sign (k.det p)) ≤ 1) :
    (∑ p ∈ E.filter (remainderRegion R C D), Real.sign (k.det p)) ≤ -1 ∧
      ∃ p ∈ E, remainderRegion R C D p ∧ k.det p < 0 := by
  rw [partition_sum hC hD hdis, hc, hd] at hm
  refine ⟨by linarith, ?_⟩
  have he : (∑ p ∈ E.filter (remainderRegion R C D), Real.sign (k.det p)) <
      ∑ _p ∈ E.filter (remainderRegion R C D), (0:ℝ) := by
    rw [Finset.sum_const_zero]
    linarith
  obtain ⟨p,hp,h⟩ := Finset.exists_lt_of_sum_lt he
  obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
  refine ⟨p,hp,hr,?_⟩
  by_contra! hn
  rcases hn.eq_or_lt with hh | hh
  · simp [← hh] at h
  · rw [Real.sign_of_pos hh] at h
    exact zero_lt_one.not_gt h

theorem zero_inside (he : ∀ z, Equilibrium k z ↔ z ∈ E)
    (hc : (∑ z ∈ E.filter (Inside C), Real.sign (k.det z)) = 1) :
    ∃ p, Surrounds k C p := by
  obtain ⟨p,hp,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc.trans_ne one_ne_zero)
  obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
  exact ⟨p,(he p).mpr hp,hi⟩

theorem four_real_zeros (hk : Generic k) (he : ∀ z, Equilibrium k z ↔ z ∈ E)
    (hdis : Disjoint {p | Inside C p} {p | Inside D p})
    (hc : (∑ p ∈ E.filter (Inside C), Real.sign (k.det p)) = 1)
    (hd : (∑ p ∈ E.filter (Inside D), Real.sign (k.det p)) = 1)
    {z : Point} (hz : z ∈ E) (h₁ : ¬Inside C z) (h₂ : ¬Inside D z) :
    FourSimple k ∧ E.card = 4 := by
  obtain ⟨p,hp⟩ := zero_inside he hc
  obtain ⟨q,hq⟩ := zero_inside he hd
  have hpq : p ≠ q := fun e => Set.disjoint_left.mp hdis hp.2 (e.symm ▸ hq.2)
  have hf := hk.of_three hp.1 hq.1 ((he z).mpr hz) hpq
    (fun e => h₁ (e ▸ hp.2)) (fun e => h₂ (e ▸ hq.2))
  obtain ⟨A,hA,h⟩ := hf.1
  have ha : E = A := Finset.ext (fun z => (he z).symm.trans (h z))
  exact ⟨hf, ha.symm ▸ hA⟩

end Coverage
end PositiveCycles
