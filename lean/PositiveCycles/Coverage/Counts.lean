/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane
public import PositiveCycles.Main
public import PositiveCycles.Symmetric
import Mathlib.Tactic.FinCases

/-! # Comparing the distributions of periodic images

A nonempty nest is recorded by a witness and a singleton by unique
existence. The unrestricted statement leaves the cardinality of the
other occupied nest unspecified. -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Examples

variable {f : Field} {p q : Point}

theorem unrestricted : QuadraticTheory := quadratic_theory plane_bound four_bound

theorem unique_of_occupied {S : Set Orbit} (hs : S.Nonempty) (hu : S.Subsingleton) :
    ∃! C, C ∈ S := by
  obtain ⟨C,hc⟩ := hs
  exact ⟨C,hc,fun _ hd => hu hd hc⟩

theorem one_small (hne : p ≠ q) (hp : Occupied f p) (hq : Occupied f q) :
    (∃! C, C ∈ Nest f p) ∨ ∃! C, C ∈ Nest f q :=
  (plane_bound f p q hne).imp (unique_of_occupied hp) (unique_of_occupied hq)

theorem four_real (h : FourReal f) (hne : p ≠ q) (hp : Occupied f p) (hq : Occupied f q) :
    (∃! C, C ∈ Nest f p) ∧ ∃! C, C ∈ Nest f q :=
  ⟨unique_of_occupied hp (four_bound _ _ _ h hne hp hq),
    unique_of_occupied hq (four_bound _ _ _ h hne.symm hq hp)⟩

theorem subset_nest : PositiveNest f p ⊆ Nest f p := fun _ hc => ⟨hc.1.1,hc.2⟩

theorem positive_unique (hp : (PositiveNest f p).Nonempty) (hu : (Nest f p).Subsingleton) :
    ∃! C, C ∈ PositiveNest f p := by
  apply unique_of_occupied hp
  intro A ha B hb
  exact hu (subset_nest ha) (subset_nest hb)

theorem before (hne : p ≠ q) (hp : (PositiveNest f p).Nonempty)
    (hq : (PositiveNest f q).Nonempty) :
    (∃! C, C ∈ PositiveNest f p) ∨ ∃! C, C ∈ PositiveNest f q :=
  (plane_bound f p q hne).imp (positive_unique hp) (positive_unique hq)

theorem before_four (h : FourReal f) : OneEach f := by
  intro p q hne hp hq
  have h₁ : Occupied f p := hp.mono subset_nest
  have h₂ : Occupied f q := hq.mono subset_nest
  exact ⟨positive_unique hp (four_bound f p q h hne h₁ h₂),
    positive_unique hq (four_bound f q p h hne.symm h₂ h₁)⟩

theorem network (N : Network) (hN : Admissible N) : OneEach (massAction N) :=
  theorem_A_direct _ (kinetic_faces (kinetic_massAction hN))

theorem exhaust (hf : Faces f) (hne : p ≠ q) {C D : Orbit}
    (hc : C ∈ PositiveNest f p) (hd : D ∈ PositiveNest f q) :
    C ≠ D ∧ ∀ E, PositiveCycle f E → E = C ∨ E = D := by
  constructor
  · rintro rfl
    exact hne ((unique_focus hc.1.1.1).1.unique hc.2 hd.2)
  intro E he
  obtain ⟨w,hw,_⟩ := (unique_focus he.1.1).1
  obtain ⟨hp,hq⟩ := theorem_A_direct f hf p q hne ⟨_,hc⟩ ⟨_,hd⟩
  rcases two_nests (f := f) (w := w) ⟨_,subset_nest hc⟩ ⟨_,subset_nest hd⟩
      ⟨_,he.1,hw⟩ hne with rfl|rfl
  · exact Or.inl (hp.unique ⟨he,hw⟩ hc)
  · exact Or.inr (hq.unique ⟨he,hw⟩ hd)

/-- Three specified distinct images in the same network have one common
enclosed equilibrium. -/
theorem triple (N : Network) (hN : Admissible N) {C D E : Orbit}
    (hc : PositiveCycle (massAction N) C) (hd : PositiveCycle (massAction N) D)
    (he : PositiveCycle (massAction N) E) (h₁ : C ≠ D) (h₂ : C ≠ E) (h₃ : D ≠ E) :
    ∃! p, Surrounds (massAction N) C p ∧ Surrounds (massAction N) D p ∧
      Surrounds (massAction N) E p := by
  have ht : AtLeast 3 {S | PositiveCycle (massAction N) S} := by
    refine ⟨![C,D,E],?_,?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [h₁,h₁.symm,h₂,h₂.symm,h₃,h₃.symm] at hij ⊢
    intro i
    fin_cases i
    · exact hc
    · exact hd
    · exact he
  obtain ⟨w,hw,hall⟩ := corollary_B_direct N hN ht
  exact ⟨w,⟨⟨hw,hall _ hc⟩,⟨hw,hall _ hd⟩,hw,hall _ he⟩,
    fun _ hv => (unique_focus hc.1.1).1.unique hv.1 ⟨hw,hall _ hc⟩⟩

theorem reflection :
    (Nest baseField Examples.p).Subsingleton ∧ (Nest baseField Examples.q).Subsingleton :=
  Symmetric.both plane_bound

end Coverage
end PositiveCycles
