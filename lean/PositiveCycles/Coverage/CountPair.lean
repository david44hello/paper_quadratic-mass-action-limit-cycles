/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.GenericSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counting the simple zeros of index one and minus one -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open scoped Classical

theorem odd_count {E : Finset Point} {k : Field} (hs : ∀ z ∈ E, k.det z ≠ 0)
    (ht : (∑ p ∈ E, Real.sign (k.det p)) = 1) : Odd E.card := by
  let P := fun z => k.det z < 0
  have he : (∑ z ∈ E, Real.sign (k.det z)) =
      ∑ z ∈ E, (1 - 2 * (if P z then 1 else 0) : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    rcases (hs z hz).lt_or_gt with h | h
    · norm_num [P, h, Real.sign_of_neg h]
    · norm_num [P, h.not_gt, Real.sign_of_pos h]
  rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole P,
    Finset.sum_const, nsmul_eq_mul, mul_one] at he
  have hc : (E.card : ℝ) = 2 * ((E.filter P).card:ℝ) + 1 := by linarith
  exact ⟨(E.filter P).card, by exact_mod_cast hc⟩

variable {k : Field} {E : Finset Point} {C D : Orbit} {R : ℝ}

theorem count_pair (he : E.card = 4) (hs : ∀ z ∈ E, k.det z ≠ 0)
    (hc : (∑ z ∈ E.filter (Inside C), Real.sign (k.det z)) = 1)
    (hd : (∑ z ∈ E.filter (Inside D), Real.sign (k.det z)) = 1)
    (hdis : Disjoint {p | Inside C p} {p | Inside D p})
    {p : Point} (hp : p ∈ E) (h₁ : ¬Inside C p) (h₂ : ¬Inside D p) :
    (E.filter (Inside C)).card = 1 ∧ (E.filter (Inside D)).card = 1 := by
  have hsep : Disjoint (E.filter (Inside C)) (E.filter (Inside D)) := by
    rw [Finset.disjoint_left]
    exact fun _ x y => Set.disjoint_left.mp hdis (Finset.mem_filter.mp x).2
      (Finset.mem_filter.mp y).2
  have hlt : E.filter (Inside C) ∪ E.filter (Inside D) ⊂ E := by
    refine ⟨Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _), ?_⟩
    intro h
    have hu := h hp
    simp [h₁,h₂] at hu
  have hh := Finset.card_lt_card hlt
  rw [Finset.card_union_of_disjoint hsep, he] at hh
  obtain ⟨s,hs'⟩ := odd_count (fun z hz => hs z (Finset.mem_filter.mp hz).1) hc
  obtain ⟨t,ht'⟩ := odd_count (fun z hz => hs z (Finset.mem_filter.mp hz).1) hd
  omega

theorem one_inside (he : ∀ z, Equilibrium k z ↔ z ∈ E)
    (hs : ∀ z ∈ E, k.det z ≠ 0)
    (hc : (∑ z ∈ E.filter (Inside C), Real.sign (k.det z)) = 1)
    (hn : (E.filter (Inside C)).card = 1) : OneInside k C := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hn
  have hx := Finset.mem_filter.mp (hp.symm ▸ Finset.mem_singleton_self p :
    p ∈ E.filter (Inside C))
  have hz := (he p).mpr hx.1
  rw [hp, Finset.sum_singleton] at hc
  refine ⟨p, ⟨hz, hx.2⟩, hc ▸ simple_index hz (hs p hx.1), ?_⟩
  intro q hq
  exact Finset.mem_singleton.mp (hp ▸ Finset.mem_filter.mpr ⟨(he q).mp hq.1, hq.2⟩)

end Coverage
end PositiveCycles
