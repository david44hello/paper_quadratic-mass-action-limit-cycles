/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Charts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # The second nullcline and its negative discriminant -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

theorem song_parameters : 24 < song.M ∧ song.M < 26 ∧ 4 < song.c ∧ song.c < 5 := by
  norm_num [song]

theorem song_bounds : song.c₂ < -9 ∧ |song.c₁| < 1/5 ∧ song.c₀ < -1/30 := by
  norm_num [Data.c₂, Data.c₁, Data.c₀, Data.k, Data.h, song]

theorem chen_disc (u v : ℝ) :
    (chen u v).disc = (-v + (1-u)/3 - 2/81)^2 +
      8/9 * (-3 + 2*(1-u)/27 + 4/729) := by
  simp only [chen, Data.disc, Data.c₂, Data.c₁, Data.c₀, Data.k, Data.h]
  ring

theorem chen_bounds {u v : ℝ} (hu : |u| ≤ 1/10) (hv : |v| ≤ 1/10) :
    |(chen u v).c₁| ≤ 179/405 ∧ (chen u v).c₂ ≤ -10618/3645 ∧ (chen u v).c₀ = -2/9 := by
  rw [abs_le] at hu hv
  simp only [chen, Data.c₂, Data.c₁, Data.c₀, Data.k, Data.h, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable {a : Data}

theorem Family.parameters (ha : Family a) : 1 < a.M ∧ 0 < a.d := by
  rcases ha with rfl | ⟨u, v, _, _, rfl⟩
  · exact ⟨by linarith [song_parameters.1], one_pos⟩
  · norm_num [chen]

theorem Family.k_bounds (ha : Family a) : 0 < a.k ∧ a.k < 1 := by
  have hm := zero_lt_one.trans ha.parameters.1
  exact ⟨div_pos one_pos hm, (div_lt_one hm).mpr ha.parameters.1⟩

theorem Family.negative (ha : Family a) : a.disc < 0 := by
  unfold Data.disc
  rcases ha with rfl | ⟨u, v, hu, hv, rfl⟩
  · obtain ⟨h₂, h₁, h₀⟩ := song_bounds
    rw [abs_lt] at h₁
    nlinarith [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₀)]
  · obtain ⟨h₁, h₂, h₀⟩ := chen_bounds hu hv
    rw [abs_le] at h₁
    rw [h₀]
    nlinarith

theorem Family.leading (ha : Family a) : a.c₂ < 0 := by
  rcases ha with rfl | ⟨u, v, hu, hv, rfl⟩
  · linarith [song_bounds.1]
  · linarith [(chen_bounds hu hv).2.1]

theorem Data.restriction (a : Data) (x : ℝ) :
    a.field.P.eval (x, a.k+a.h*x) = a.c₂*x^2 + a.c₁*x + a.c₀ := by
  simp only [Data.field, Quad.eval, Data.c₂, Data.c₁, Data.c₀]
  ring

theorem Family.strict (ha : Family a) (x : ℝ) : a.field.P.eval (x, a.k+a.h*x) < 0 := by
  rw [Data.restriction]
  have h := ha.negative
  unfold Data.disc at h
  by_contra! hn
  linarith [sq_nonneg (2*a.c₂*x+a.c₁), mul_nonpos_of_nonpos_of_nonneg ha.leading.le hn]

def nullcline (a : Data) : Line := ⟨a.d, -a.M, 1⟩

theorem on_nullcline (ha : Family a) {z : Point} (hz : (nullcline a).eval z = 0) :
    z.2 = a.k + a.h*z.1 := by
  have hm := (zero_lt_one.trans ha.parameters.1).ne'
  simp only [Line.eval, Line.linear, nullcline] at hz
  unfold Data.k Data.h
  field_simp
  linarith

theorem nullcline_negative (ha : Family a) {z : Point} (hz : (nullcline a).eval z = 0) :
    a.field.P.eval z < 0 := by
  have he : z = (z.1, a.k+a.h*z.1) := Prod.ext rfl (on_nullcline ha hz)
  exact (congrArg a.field.P.eval he).trans_lt (ha.strict _)

theorem second_factor (a : Data) (z : Point) :
    a.field.Q.eval z = z.1 * (nullcline a).eval z := by
  simp only [Data.field, Quad.eval, nullcline, Line.eval, Line.linear]
  ring

theorem classical_roots (a : Data) (ha : Family a) :
    a.disc < 0 ∧ a.field.det 0 = 1 ∧ a.field.det (0,1) = a.M-1 ∧
    ∀ z, Equilibrium a.field z ↔ z = 0 ∨ z = (0,1) := by
  refine ⟨ha.negative, ?_, ?_, ?_⟩
  · simp [Data.field, Field.det, Quad.dx, Quad.dy]
  · simp [Data.field, Field.det, Quad.dx, Quad.dy]
    ring
  rintro ⟨x, y⟩
  constructor
  · intro h
    have hp : a.field.P.eval (x,y) = 0 := congrArg Prod.fst h
    have hq : a.field.Q.eval (x,y) = 0 := congrArg Prod.snd h
    rw [second_factor] at hq
    have hx : x = 0 := (mul_eq_zero.mp hq).resolve_right fun he =>
      (nullcline_negative ha he).ne hp
    subst x
    simp [Data.field, Quad.eval] at hp
    have he : y * (y-1) = 0 := by linarith
    rcases mul_eq_zero.mp he with h | h
    · exact Or.inl (Prod.ext rfl h)
    · exact Or.inr (Prod.ext rfl (sub_eq_zero.mp h))
  · rintro (he | he) <;> rw [he] <;> simp [Equilibrium, Field.eval, Data.field, Quad.eval, Prod.mk_zero_zero]

end Charts
end PositiveCycles
