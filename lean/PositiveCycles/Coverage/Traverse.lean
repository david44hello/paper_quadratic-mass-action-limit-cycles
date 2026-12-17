/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Rays
public import PositiveCycles.SectionBase
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Orienting a periodic orbit by the sign of the angular velocity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {f : Field} {C : Orbit} {p z : Point} {γ : ℝ → Point} {T : ℝ}

theorem least_injective (h : ∀ s ∈ Ioo 0 T, ∀ t, γ (t+s) ≠ γ t) :
    InjOn γ (Ico 0 T) := by
  have hne {x y : ℝ} (hx : x ∈ Ico 0 T) (hy : y ∈ Ico 0 T) (hlt : x < y) :
      γ y ≠ γ x := by
    have hu : y-x ∈ Ioo 0 T := ⟨sub_pos.mpr hlt, (sub_le_self _ hx.1).trans_lt hy.2⟩
    simpa using h (y-x) hu x
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun hyx => hne hy hx hyx he)
    (le_of_not_gt fun hxy => hne hx hy hxy he.symm)

theorem pass (hc : PeriodicOrbit f C) (hp : Surrounds f C p) (hz : z ∈ C) :
    ∃ (γ : ℝ → Point) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ range γ = C ∧
      InjOn γ (Ico 0 T) ∧ γ 0 = z ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ t, HasDerivAt γ (σ • f.eval (γ t)) t ∧ 0 < cross (γ t - p) (σ • f.eval (γ t)) := by
  obtain ⟨η, P, h, rfl⟩ := hc
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨hh, he⟩ := Section.shifted h u
  obtain ⟨T, ht, hl⟩ := Examples.ChordZero.least_period hh
  let g := fun t => η (t+u)
  have hs (t : ℝ) : 0 < f.Q.dx p * cross (g t - p) (f.eval (g t)) :=
    orbit_rotation ⟨η, P, h, rfl⟩ hp (mem_range_self _)
  rcases le_total 0 (f.Q.dx p) with ha | ha
  · refine ⟨g, T, ht.1, ht.2.1, he, least_injective hl, by simp [g], 1, Or.inl rfl, ?_⟩
    intro t
    rw [one_smul]
    exact ⟨ht.2.2.1 t, pos_of_mul_pos_right (hs t) ha⟩
  · have hr : range (fun t => g (0-t)) = range g := by
      ext w
      exact ⟨fun ⟨t, ht⟩ => ⟨0-t, ht⟩, fun ⟨t, ht⟩ => ⟨0-t, by simpa using ht⟩⟩
    have hrev : ∀ s ∈ Ioo 0 T, ∀ t, g (0-(t+s)) ≠ g (0-t) := by
      intro s hs' t heq
      exact hl s hs' (0-(t+s)) (by rw [show 0-(t+s)+s = 0-t by ring]; exact heq.symm)
    refine ⟨fun t => g (0-t), T, ht.1, ht.2.1.const_sub 0, hr.trans he,
      least_injective hrev, by simp [g], -1, Or.inr rfl, ?_⟩
    intro t
    refine ⟨(ht.2.2.1 (0-t)).scomp t ((hasDerivAt_id' t).const_sub 0), ?_⟩
    have hneg := (mul_pos_iff.mp (hs (0-t))).resolve_left (fun h' => ha.not_gt h'.1)
    rw [neg_one_smul]
    have hcross (x y : Point) : cross x (-y) = -cross x y := by
      simp [cross]
      ring
    rw [hcross]
    exact neg_pos.mpr hneg.2

end Coverage
end PositiveCycles
