/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Model
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Traversing a branch in the direction of increasing height -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison

/-- Coordinates are radius and height. The rate permits a nonconstant
time change. Negative radii describe the opposite branch. -/
structure Journey (W : Wing 0) (S : Orbit) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  rate : ℝ → ℝ
  T : ℝ
  positive : ∀ t, 0 < rate t
  period : 0 < T
  px : Function.Periodic x T
  py : Function.Periodic y T
  dx : ∀ t, HasDerivAt x (-rate t * (y t + W.A (x t))) t
  dy : ∀ t, HasDerivAt y (rate t * W.B (x t)) t
  path : ∀ t, (x t,y t) ∈ S
  image : range y = Prod.snd '' S
  regular : ∀ t, x t = 0 → y t ≠ 0
  atZero : ∀ t, W.B (x t) = 0 → x t = 0
  bound : ∀ t, x t ≤ W.M

structure Branch (W : Wing 0) (S : Orbit) (l h : ℝ) (x : ℝ → ℝ) : Prop
    extends Leg W l h x where
  path : ∀ y ∈ Icc l h, (x y,y) ∈ S

variable {W : Wing 0} {S : Orbit} {l h t u v : ℝ}

namespace Journey
variable (g : Journey W S)

theorem cx : Continuous g.x := continuous_iff_continuousAt.mpr fun t => (g.dx t).continuousAt
theorem cy : Continuous g.y := continuous_iff_continuousAt.mpr fun t => (g.dy t).continuousAt

theorem up (hx : g.x t = 0) (hy : g.y t < 0) : Slices.Up g.x t := by
  apply Slices.up_of_pos (g.dx t) hx
  rw [hx,W.atA,add_zero]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (g.positive _)) hy

theorem down (hx : g.x t = 0) (hy : 0 < g.y t) : Slices.Up (fun r => -g.x r) t := by
  apply Slices.up_of_pos (g.dx t).neg (neg_eq_zero.mpr hx)
  rw [hx,W.atA,add_zero,neg_mul,neg_neg]
  exact mul_pos (g.positive _) hy

theorem rising (hp : 0 < g.x t) : 0 < g.rate t * W.B (g.x t) :=
  mul_pos (g.positive _) (W.positive _ ⟨hp,g.bound _⟩)

theorem mono (hp : ∀ t ∈ Ioo u v, 0 < g.x t) : StrictMonoOn g.y (Icc u v) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) g.cy.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(g.dy t).deriv]
  exact g.rising (hp _ ht)

theorem rise (hu : u < v) (hp : ∀ t ∈ Ioo u v, 0 < g.x t) : g.y u < g.y v :=
  g.mono hp (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu

theorem on_axis (hd : g.rate t * W.B (g.x t) = 0) : g.x t = 0 :=
  g.atZero _ ((mul_eq_zero.mp hd).resolve_left (g.positive t).ne')

theorem lowest (h : ∀ u, g.y t ≤ g.y u) : g.x t = 0 ∧ g.y t < 0 := by
  have hm : IsLocalMin g.y t := Eventually.of_forall h
  have hx := g.on_axis (hm.hasDerivAt_eq_zero (g.dy t))
  refine ⟨hx,(g.regular t hx).lt_or_gt.resolve_right (fun hy => ?_)⟩
  obtain ⟨r,hr,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (g.down hx hy).1
  exact (g.rise hr (fun _ hu => neg_neg_iff_pos.mp (hh hu))).not_ge (h r)

theorem highest (h : ∀ u, g.y u ≤ g.y t) : g.x t = 0 ∧ 0 < g.y t := by
  have hm : IsLocalMax g.y t := Eventually.of_forall h
  have hx := g.on_axis (hm.hasDerivAt_eq_zero (g.dy t))
  refine ⟨hx,(g.regular t hx).lt_or_gt.resolve_left (fun hy => ?_)⟩
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (g.up hx hy).2
  exact (g.rise hr (fun _ hu => hh hu)).not_ge (h r)

end Journey

end InvariantBranch
end PositiveCycles
