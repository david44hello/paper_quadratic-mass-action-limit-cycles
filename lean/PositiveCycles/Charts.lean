/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Targets

/-! # The two classical systems and the coordinate chart retaining the origin nest -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

/-- The parameters are in the order A, d, c, M, λ of the two nullclines. -/
structure Data where
  A : ℝ
  d : ℝ
  c : ℝ
  M : ℝ
  lam : ℝ

def Data.field (a : Data) : Field :=
  ⟨⟨0, a.lam, -1, -a.A, a.c, 1⟩, ⟨0, 1, 0, a.d, -a.M, 0⟩⟩

def Data.k (a : Data) := 1/a.M
def Data.h (a : Data) := a.d/a.M
def Data.c₂ (a : Data) := -a.A + a.c*a.h + a.h^2
def Data.c₁ (a : Data) := a.lam - a.h + a.c*a.k + 2*a.k*a.h
def Data.c₀ (a : Data) := a.k^2 - a.k
def Data.disc (a : Data) := a.c₁^2 - 4*a.c₂*a.c₀

/-- Parameters from Galias and Tucker, equation (1). -/
def song : Data :=
  ⟨10, 1, 5 - 1/10^13, 25 + 8/10^52 - 9/10^13, -(1/10^200)⟩

/-- Chen and Wang in the form of Yu and Zeng, equation (12). -/
def chen (u v : ℝ) : Data := ⟨3, 2/9, 1-u, 3, -v⟩

def Family (a : Data) :=
  a = song ∨ ∃ u v : ℝ, |u| ≤ 1/10 ∧ |v| ≤ 1/10 ∧ a = chen u v

/-- The invertible affine map `z ↦ w + L z` with either time direction. -/
def Inward (f g : Field) (L : Point ≃ₗ[ℝ] Point) (w : Point) (s : ℝ) :=
  Faces g ∧ (s = 1 ∨ s = -1) ∧ ∀ z, g.eval (w + L z) = s • L (f.eval z)

def chart (a : Data) (z : Point) : Point := (z.1 - 20*(z.2-a.k), a.k-z.2)
def back (a : Data) (z : Point) : Point := (z.1-20*z.2, a.k-z.2)

def Retains (a : Data) (g : Field) :=
  Kinetic g ∧ (∀ z, g.eval (chart a z) =
    (-(a.field.P.eval z) + 20*a.field.Q.eval z, a.field.Q.eval z)) ∧
  (∀ C, C ∈ Nest a.field 0 → PositiveCycle g (chart a '' C)) ∧
  (∀ C, C ∈ Nest a.field (0,1) → ¬ PositiveCycle g (chart a '' C))

/-- The exact number of positive limit cycles as a count of distinct images. -/
def ExactlyThree (g : Field) :=
  AtLeast 3 {C | PositiveCycle g C} ∧ ¬ AtLeast 4 {C | PositiveCycle g C}

/-- The count for the original field in Galias and Tucker (2022), equation (1),
Theorem 1, Lemmas 2–3 and Figure 2, with widened section intervals.
The proof of `song_count` supplies this statement. -/
def SonglingCount : Prop :=
  ∃ (C : Fin 3 → Orbit) (D : Orbit), Function.Injective C ∧
    (∀ i, C i ≠ D) ∧
    (∀ i, LimitCycle song.field (C i) ∧ ∃ y ∈ Ioo (0 : ℝ) (1/1000), (0,y) ∈ C i) ∧
    (LimitCycle song.field D ∧ ∃ y ∈ Ioo (1/24 : ℝ) 1, (0,y) ∈ D) ∧
    ∀ E, LimitCycle song.field E → E = D ∨ ∃ i, E = C i

end Charts
end PositiveCycles
