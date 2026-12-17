/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Distribution
public import PositiveCycles.Examples.Realization
import Mathlib.Tactic.NormNum

/-! # From the distribution theorem to a single nest and the supremum criterion -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

theorem AtLeast.restrict {m n : ℕ} {S : Set Orbit} (h : AtLeast n S) (hm : m ≤ n) :
    AtLeast m S := by
  obtain ⟨C, hinj, hmem⟩ := h
  exact ⟨fun i => C (Fin.castLE hm i), fun _ _ e => Fin.ext (congrArg (@Fin.val n) (hinj e)),
    fun _ => hmem _⟩

theorem AtLeast.mono {n : ℕ} {S T : Set Orbit} (h : AtLeast n S) (hst : S ⊆ T) :
    AtLeast n T := by
  obtain ⟨C, hinj, hmem⟩ := h
  exact ⟨C, hinj, fun i => hst (hmem i)⟩

/-- Three distinct positive orbits suffice, even if the total number is unknown. -/
theorem common_of_faces (z : QuadraticTheory) (s : JordanSlices) (r : ReturnTheory)
    (f : Field) (hf : Faces f) (hn : AtLeast 3 {C | PositiveCycle f C}) :
    ∃ p, Equilibrium f p ∧ ∀ C, PositiveCycle f C → Inside C p := by
  obtain ⟨C, hinj, hc⟩ := hn
  change ∀ i, PositiveCycle f (C i) at hc
  obtain ⟨p, hp, _⟩ := z.unique f _ (hc 0).1
  refine ⟨p, hp.1, ?_⟩
  intro D hd
  obtain ⟨q, hq, _⟩ := z.unique f D hd.1
  by_cases heq : p = q
  · exact heq.symm ▸ hq.2
  have hp₀ : C 0 ∈ PositiveNest f p := ⟨hc 0, hp⟩
  have hq₀ : D ∈ PositiveNest f q := ⟨hd, hq⟩
  obtain ⟨su, sv⟩ := distribution z s r f hf p q heq ⟨_, hp₀⟩ ⟨_, hq₀⟩
  have other (i : Fin 3) (hi : i ≠ 0) : C i = D := by
    obtain ⟨w, hw, _⟩ := z.unique f _ (hc i).1
    rcases z.atMostTwo f p q w ⟨_, (hc 0).1, hp⟩ ⟨_, hd.1, hq⟩
        ⟨_, (hc i).1, hw⟩ heq with rfl | rfl
    · exact (hi (hinj (su.unique ⟨hc i, hw⟩ hp₀))).elim
    · exact sv.unique ⟨hc i, hw⟩ hq₀
  exact (show (1 : Fin 3) ≠ 2 by decide) (hinj ((other 1 (by decide)).trans
    (other 2 (by decide)).symm)) |>.elim

/-- Corollary B. Every positive limit cycle surrounds the same equilibrium. -/
theorem common_equilibrium (z : QuadraticTheory) (s : JordanSlices) (r : ReturnTheory)
    (N : Network) (hN : Admissible N) (hn : AtLeast 3 {C | PositiveCycle (massAction N) C}) :
    ∃ p, Equilibrium (massAction N) p ∧ ∀ C, PositiveCycle (massAction N) C → Inside C p :=
  common_of_faces z s r _ (kinetic_faces ((kinetic_iff _).mpr ⟨N, hN, rfl⟩)) hn

/-- Each positive finite threshold of the supremum is witnessed by a network.
This does not require a uniform upper bound on the number of cycles. -/
theorem threshold_iff (n : ℕ) : (↑(n + 1) : ℕ∞) ≤ S₂ ↔
    ∃ N : Network, Admissible N ∧ AtLeast (n+1) {C | PositiveCycle (massAction N) C} := by
  constructor
  · intro hs
    by_contra hw
    have hmax : S₂ ≤ (n : ℕ∞) := by
      refine iSup_le fun k => iSup_le fun hk => Nat.cast_le.mpr ?_
      by_contra! hlt
      obtain ⟨N, hN, hc⟩ := hk
      exact hw ⟨N, hN, hc.restrict hlt⟩
    exact (Nat.not_succ_le_self n) (Nat.cast_le.mp (hs.trans hmax))
  · intro hw
    exact le_iSup_of_le (n+1) (le_iSup_of_le hw le_rfl)

/-- The integer supremum formulation, including the unbounded case. -/
theorem four_threshold (z : QuadraticTheory) (s : JordanSlices) (r : ReturnTheory) :
    4 ≤ S₂ ↔ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p) := by
  have h4 : (4 : ℕ∞) = ((↑(3 + 1 : ℕ)) : ℕ∞) := by norm_num
  rw [h4, threshold_iff]
  constructor
  · rintro ⟨N, hN, hc⟩
    obtain ⟨p, hp, hall⟩ := common_equilibrium z s r N hN (hc.restrict (by decide))
    exact ⟨N, p, hN, hc.mono fun C h => ⟨h, hp, hall C h⟩⟩
  · rintro ⟨N, p, hN, hc⟩
    exact ⟨N, hN, hc.mono fun _ h => h.1⟩

end PositiveCycles
