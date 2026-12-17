/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Rotation
public import PositiveCycles.Geometry

/-! # The nonhyperbolic alternatives for two occupied nests -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

variable {f : Field} {p q : Point} {C D : Orbit}

/-- Independent choices of the determinant signs on two specified cycles.
The perturbation fixes their two enclosed equilibria. -/
def IndependentTurns (f : Field) (p q : Point) : Prop :=
  ∀ C ∈ Nest f p, ∀ D ∈ Nest f q, ∀ s t : Bool, ∃ H : Field,
    Equilibrium H p ∧ Equilibrium H q ∧ Pushes f H C s ∧ Pushes f H D t

theorem Equilibrium.pencil_eq (hf : Equilibrium f p) {H : Field} (hH : Equilibrium H p) (s : ℝ) :
    Equilibrium (pencil f H s) p := by
  unfold Equilibrium at *
  rw [eval_pencil, hf, hH, smul_zero, add_zero]

theorem PairPersists.not_singleton (hp : PairPersists f p) (he : Equilibrium f p) :
    ¬ (Nest f p).Subsingleton := hp.self_of_nhds he

/-- If one selected cycle splits into two, the fate of the other cycle
in its nest is immaterial. -/
theorem no_second_split (z : QuadraticTheory) (r : ReturnTheory)
    (hne : p ≠ q) (rot : IndependentTurns f p q)
    (hp : ¬(Nest f p).Subsingleton) (hD : D ∈ Nest f q)
    (s : Bool) (hd : Splits f D q s) : False := by
  have hq := hD.2.1
  rcases pair_or_split r hp with hpair | ⟨C, hc, t, ht⟩
  · obtain ⟨C, hc, -⟩ := Set.not_subsingleton_iff.mp hp
    have h₁ := (pencil_tendsto f (spinFor f s)).eventually hpair
    have h₂ := hd _ (spin_pushes hD.1 s)
    obtain ⟨a, ha, hb⟩ := (h₁.and h₂).exists
    have he₁ := (turn_zero s a f p).mpr hc.2.1
    have he₂ := (turn_zero s a f q).mpr hq
    exact (z.distribution (turn s a f) p q hne).elim (ha he₁) (hb.not_singleton he₂)
  · obtain ⟨H, hHp, hHq, hC, hD'⟩ := rot C hc D hD t s
    obtain ⟨a, ha, hb⟩ := ((ht H hC).and (hd H hD')).exists
    exact (z.distribution (pencil f H a) p q hne).elim
      (ha.not_singleton (hc.2.1.pencil_eq hHp a)) (hb.not_singleton (hq.pencil_eq hHq a))

theorem second_persists (z : QuadraticTheory) (r : ReturnTheory)
    (hne : p ≠ q) (rot : IndependentTurns f p q)
    (hp : ¬(Nest f p).Subsingleton) (hq : Occupied f q) :
    ∀ᶠ g in 𝓝 f, Equilibrium g q → Occupied g q := by
  obtain ⟨D, hD⟩ := hq
  obtain ⟨W⟩ := r f D q univ hD isOpen_univ (subset_univ _)
  rcases W.dichotomy with h | ⟨s, hs⟩
  · filter_upwards [h] with g hg
    intro he
    obtain ⟨A, ha, _⟩ := hg he
    exact ⟨A, ha⟩
  · exact (no_second_split z r hne rot hp hD s hs).elim

/-- First fix a splitting rotation if necessary, and only then pass to
the four-real approximants. Neither perturbation needs the face signs. -/
theorem distribution_of_turns (z : QuadraticTheory) (r : ReturnTheory)
    (hne : p ≠ q) (rot : IndependentTurns f p q)
    (h : Approximable f p q) (hq : Occupied f q) : (Nest f p).Subsingleton := by
  by_contra hp
  have hpersist := second_persists z r hne rot hp hq
  rcases pair_or_split r hp with hpair | ⟨C, hC, s, hs⟩
  · exact h.forbid_pair z hne id continuous_id (fun _ _ he => he) (fun _ he => he) hpair hpersist
  · have h₁ := hs _ (spin_pushes hC.1 s)
    have h₂ := (pencil_tendsto f (spinFor f s)).eventually (eventually_eventually_nhds.mpr hpersist)
    obtain ⟨t, ht, ht'⟩ := (h₁.and h₂).exists
    exact h.forbid_pair z hne (turn s t) (continuous_turn s t)
      (fun g x => (turn_zero s t g x).mpr) (fun _ => turn_four s t) ht ht'

end PositiveCycles
