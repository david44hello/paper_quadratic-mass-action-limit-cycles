/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.WeightPair
public import PositiveCycles.Corollary
import Mathlib.Tactic.NormNum

/-! # Distribution from the four-equilibrium theorem alone

Only the full-plane four-equilibrium result, Zegeling's Theorem 5.4,
enters as an explicit hypothesis. The theorem `four_bound` supplies it.
The argument avoids the unrestricted two-nest bound when both original
orbits are positive.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

theorem singleton_of_four (both : FourBound) {f : Field} {p q : Point} (hf : Faces f)
    (hne : p ≠ q) (h₁ : (PositiveNest f p).Nonempty)
    (h₂ : (PositiveNest f q).Nonempty) : ∃! C, C ∈ PositiveNest f p := by
  obtain ⟨C,hc,hp⟩ := h₁
  obtain ⟨D,hd,hq⟩ := h₂
  have hu := Weighted.singleton both hf (hp.2.positive hc.2) (hq.2.positive hd.2) hne
    ⟨C,hc.1,hp⟩ ⟨D,hd.1,hq⟩
  exact ⟨C,⟨hc,hp⟩,fun E he => hu ⟨he.1.1,he.2⟩ ⟨hc.1,hp⟩⟩

theorem theorem_A_of_four (both : FourBound) (f : Field) (hf : Faces f) : OneEach f := by
  intro p q hne hp hq
  exact ⟨singleton_of_four both hf hne hp hq,singleton_of_four both hf hne.symm hq hp⟩

theorem single_focus (both : FourBound)
    (f : Field) (hf : Faces f) (hn : AtLeast 3 {C | PositiveCycle f C}) :
    ∃ p, Equilibrium f p ∧ ∀ C, PositiveCycle f C → Inside C p := by
  obtain ⟨C, hinj, hc⟩ := hn
  change ∀ i, PositiveCycle f (C i) at hc
  obtain ⟨p, hp, _⟩ := (unique_focus (hc 0).1.1).1
  refine ⟨p, hp.1, ?_⟩
  intro D hd
  obtain ⟨q, hq, _⟩ := (unique_focus hd.1.1).1
  by_cases heq : p = q
  · exact heq.symm ▸ hq.2
  have hp₀ : C 0 ∈ PositiveNest f p := ⟨hc 0, hp⟩
  have hq₀ : D ∈ PositiveNest f q := ⟨hd, hq⟩
  obtain ⟨su, sv⟩ := theorem_A_of_four both f hf p q heq ⟨_, hp₀⟩ ⟨_, hq₀⟩
  have other (i : Fin 3) (hi : i ≠ 0) : C i = D := by
    obtain ⟨w, hw, _⟩ := (unique_focus (hc i).1.1).1
    rcases two_nests (f := f) (p := p) (q := q) (w := w) ⟨_, (hc 0).1, hp⟩ ⟨_, hd.1, hq⟩
        ⟨_, (hc i).1, hw⟩ heq with rfl | rfl
    · exact (hi (hinj (su.unique ⟨hc i, hw⟩ hp₀))).elim
    · exact sv.unique ⟨hc i, hw⟩ hq₀
  exact (show (1 : Fin 3) ≠ 2 by decide) (hinj ((other 1 (by decide)).trans
    (other 2 (by decide)).symm)) |>.elim

theorem corollary_B_of_four (both : FourBound)
    (N : Network) (hN : Admissible N) (hn : AtLeast 3 {C | PositiveCycle (massAction N) C}) :
    ∃ p, Equilibrium (massAction N) p ∧ ∀ C, PositiveCycle (massAction N) C → Inside C p :=
  single_focus both _ (kinetic_faces (kinetic_massAction hN)) hn

theorem threshold_B_of_four (both : FourBound) :
    4 ≤ S₂ ↔ ∃ (N : Network) (p : Point), Admissible N ∧
      AtLeast 4 (PositiveNest (massAction N) p) := by
  have h4 : (4 : ℕ∞) = ((↑(3 + 1 : ℕ)) : ℕ∞) := by norm_num
  rw [h4, threshold_iff]
  constructor
  · rintro ⟨N, hN, hc⟩
    obtain ⟨p, hp, hall⟩ := corollary_B_of_four both N hN (hc.restrict (by decide))
    exact ⟨N, p, hN, hc.mono fun C h => ⟨h, hp, hall C h⟩⟩
  · rintro ⟨N, p, hN, hc⟩
    exact ⟨N, hN, hc.mono fun _ h => h.1⟩

end PositiveCycles
