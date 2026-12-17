/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Loop
public import PositiveCycles.Pairing.Leg
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An increasing piece at either global extreme of the height -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

namespace Loop

variable {f : Field} {a s : ℝ} {C : Orbit} (g : Loop f a s C) {u v t : ℝ}

def width (t : ℝ) := s*(a-g.x t)

theorem cx : Continuous g.x := continuous_iff_continuousAt.mpr fun t => (g.dx t).continuousAt
theorem cy : Continuous g.y := continuous_iff_continuousAt.mpr fun t => (g.dy t).continuousAt
theorem cw : Continuous g.width := continuous_const.mul (continuous_const.sub g.cx)
theorem pw : Function.Periodic g.width g.T := fun t => by unfold width; rw [g.px t]

include g in
theorem signed : s ≠ 0 := by
  rcases g.sign with h|h <;> rw [h] <;> norm_num

theorem dw (t : ℝ) : HasDerivAt g.width (primitive f (g.x t)-g.y t) t := by
  convert! ((g.dx t).const_sub a).const_mul s using 1
  rcases g.sign with rfl|rfl <;> ring

theorem axis (hw : g.width t = 0) : g.x t = a :=
  (sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left g.signed)).symm

theorem zero (hx : g.x t = a) : g.width t = 0 := by simp [width,hx]

theorem up (hx : g.x t = a) (hy : g.y t < primitive f a) : Slices.Up g.width t :=
  Slices.up_of_pos (g.dw t) (g.zero hx) (by rw [hx]; exact sub_pos.mpr hy)

theorem down (hx : g.x t = a) (hy : primitive f a < g.y t) :
    Slices.Up (fun r => -g.width r) t :=
  Slices.up_of_pos (g.dw t).neg (neg_eq_zero.mpr (g.zero hx))
    (by rw [hx]; exact neg_pos.mpr (sub_neg.mpr hy))

theorem rising (hp : 0 < g.width t) : 0 < -s*force f (g.x t) := by
  have hn : g.x t ≠ a := fun he => hp.ne' (g.zero he)
  apply pos_of_mul_pos_right _ hp.le
  convert g.restoring t hn using 1
  unfold width
  rcases g.sign with rfl|rfl <;> ring

theorem mono (hp : ∀ t ∈ Ioo u v, 0 < g.width t) : StrictMonoOn g.y (Icc u v) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) g.cy.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(g.dy t).deriv]
  exact g.rising (hp _ ht)

theorem rise (hu : u < v) (hp : ∀ t ∈ Ioo u v, 0 < g.width t) : g.y u < g.y v :=
  g.mono hp (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu

theorem on_axis (hd : -s*force f (g.x t) = 0) : g.x t = a :=
  g.atZero _ ((mul_eq_zero.mp hd).resolve_left (neg_ne_zero.mpr g.signed))

theorem lowest (h : ∀ u, g.y t ≤ g.y u) : g.x t = a ∧ g.y t < primitive f a := by
  have hm : IsLocalMin g.y t := Eventually.of_forall h
  have hx := g.on_axis (hm.hasDerivAt_eq_zero (g.dy t))
  refine ⟨hx,(g.regular t hx).lt_or_gt.resolve_right (fun hy => ?_)⟩
  obtain ⟨r,hr,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (g.down hx hy).1
  exact (g.rise hr (fun _ hu => neg_neg_iff_pos.mp (hh hu))).not_ge (h r)

theorem highest (h : ∀ u, g.y u ≤ g.y t) : g.x t = a ∧ primitive f a < g.y t := by
  have hm : IsLocalMax g.y t := Eventually.of_forall h
  have hx := g.on_axis (hm.hasDerivAt_eq_zero (g.dy t))
  refine ⟨hx,(g.regular t hx).lt_or_gt.resolve_left (fun hy => ?_)⟩
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (g.up hx hy).2
  exact (g.rise hr (fun _ hu => hh hu)).not_ge (h r)

end Loop

end Cherkas
end PositiveCycles
