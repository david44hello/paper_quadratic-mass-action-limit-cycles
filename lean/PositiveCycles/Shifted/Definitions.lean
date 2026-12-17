/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SignChange

/-! # Keeping sign changes after choosing a new reference field -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Shifted

open SignChange

variable {f : Field} {C U : Orbit} {p : Point}

def PersistsAt (W : ReturnWindow f C p U) (g : Field) (s : ℝ) (A : Orbit) : Prop :=
  ∀ V : Orbit, IsOpen V → A ⊆ V → ∀ ε : ℝ, 0 < ε →
    ∃ a b : ℝ, s-ε < a ∧ a < s ∧ s < b ∧ b < s+ε ∧
      Icc a b ⊆ Ioo (-W.r) W.r ∧ W.D g a * W.D g b < 0 ∧
      ∀ᶠ k in 𝓝 g, 0 < W.D g a * W.D k a ∧ 0 < W.D g b * W.D k b ∧
        W.D k a * W.D k b < 0 ∧ AnalyticOnNhd ℝ (W.D k) (Icc a b) ∧
        (∀ t ∈ Icc a b, FirstReturn k W.x W.v W.R t (W.D k t)) ∧
        ∃ t ∈ Ioo a b, Changes (W.D k) t ∧ ∃ B, Realizes W k V t B

def Hit (x v : Point) (r s : ℝ) (g : Field) (V : Orbit) : Prop :=
  ∃ T : ℝ, 0 < T ∧ MapsTo (LocalFlow.flow g (SectionPoint x v s)) (Icc 0 T) V ∧
    ∃ t ∈ Ioo (-r) r, LocalFlow.flow g (SectionPoint x v s) T = SectionPoint x v t

def Near (W : ReturnWindow f C p U) (g : Field) (s : ℝ) : Prop :=
  s ∈ Ioo (-W.r) W.r ∧ cross (g.eval (SectionPoint W.x W.v s)) W.v ≠ 0 ∧
  (∀ t ∈ Icc (-W.r) W.r, ContinuousAt (fun k => W.D k t) g) ∧
  (∀ᶠ k in 𝓝 g, Returns W k W.r) ∧
  ∀ᶠ y : Field × ℝ in 𝓝 (g,s), IsolatedZero (W.D y.1) y.2 →
    ∃ A, Realizes W y.1 univ y.2 A

end Shifted
end PositiveCycles
