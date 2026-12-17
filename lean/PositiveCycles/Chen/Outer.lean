/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Turning
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # An isolated cycle in each of the two outer bands -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Shape

theorem edge (g : Shape) (γ : ℝ → Point) (h₀ : γ 0 = (0,-g.b/3))
    (hd : HasDerivAt γ (g.field.eval (γ 0)) 0) (hs : ∀ t, γ t ∈ g.region) : False := by
  rw [eval] at hd
  have hh := (vel_snd hd).sub (((vel_fst hd).div_const 1000).const_add (-g.b/3))
  have hm : IsLocalMin (fun t => (γ t).2 - g.line (γ t).1) 0 := by
    apply Eventually.of_forall
    intro t
    change (γ 0).2 - g.line (γ 0).1 ≤ (γ t).2 - g.line (γ t).1
    rw [h₀]
    simp only [line,zero_div,add_zero,sub_self]
    exact sub_nonneg.mpr (hs t).2.1
  have he : g.Q (γ 0).1 (γ 0).2 - g.P (γ 0).1 (γ 0).2/1000 = 0 :=
    hm.hasDerivAt_eq_zero hh
  rw [h₀] at he
  exact (g.tilt 0).ne' (by simpa [line] using he)

namespace Band
variable {g : Shape} (h : Band g)

theorem cycle : ∃ D : Orbit, LimitCycle g.field D ∧ ∃ y ∈ Ioc (-g.b/3) h.U, (0,y) ∈ D ∧
    ∀ t : ℝ, t < 0 → (0,t) ∈ D → t = y := by
  obtain ⟨e,he,hU,hs⟩ := h.cutoff
  let K := h.K ∩ {z | e ≤ g.weight z}
  have hi : Turn.Inward g.field.eval K := by
    rintro γ ⟨hz,hz'⟩ hd
    have hp := positive_right ((g.derivative hd).sub_const e) (sub_nonneg.mpr hz') (by
      intro ha
      apply hs _ hz
      rw [show g.weight (γ 0) = e from sub_eq_zero.mp ha]
      exact ⟨he.le,le_rfl⟩)
    filter_upwards [h.inward γ hz hd,hp] with t ht ht'
    exact ⟨ht,sub_nonneg.mp ht'.le⟩
  have ha : ∀ {y : ℝ}, y < 0 → ((0,y) ∈ K ↔ y ∈ Icc (-g.b/3) h.U) := by
    intro y hy
    refine ⟨fun hz => (h.axis hy).mp hz.1,fun hz => ⟨(h.axis hy).mpr hz,?_⟩⟩
    have hl : -(7/10) ≤ y := (h.sub ((h.axis hy).mpr hz)).1
    change e ≤ g.weight (0,y)
    rw [show g.weight (0,y) = (1+y)*y^2 by simp only [weight,W,P,Q]; ring]
    have h₂ : h.U^2 ≤ y^2 := by nlinarith [hz.2,h.interval.2]
    exact hU.le.trans (mul_le_mul (by linarith) h₂ (sq_nonneg _) (by linarith))
  let T : Trap g.field := {
    K := K
    L := -g.b/3
    U := h.U
    s := 1
    sign := Or.inl rfl
    interval := h.interval
    compact := h.compact.inter_right (isClosed_le continuous_const g.cw)
    inward := hi
    wpos := fun z hz => by rw [g.raw]; exact he.trans_le hz.2
    axis := ha
    vertical := g.vertical
    edge := fun γ h₀ hd hh => g.edge γ h₀ hd fun t => h.sub (hh t).1 }
  exact T.isolated

end Band
end Shape

end Charts.Chen
end PositiveCycles
