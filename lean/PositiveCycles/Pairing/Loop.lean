/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Graph
public import PositiveCycles.Crossings
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-! # Global extrema of a periodic parametrization lie on the transverse axis -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

/-- The clock is positive and continuous but need not have the period
of the two coordinates. Only the portion with positive x is used as an arc. -/
structure Loop (L : Side) where
  x : ℝ → ℝ
  z : ℝ → ℝ
  r : ℝ → ℝ
  T : ℝ
  period : 0 < T
  periodicX : Function.Periodic x T
  periodicZ : Function.Periodic z T
  speed : ∀ t, 0 < r t
  cont : Continuous r
  dx : ∀ t, HasDerivAt x (r t * (L.A (x t) - exp (z t))) t
  dz : ∀ t, HasDerivAt z (r t * L.B (x t)) t
  bound : ∀ t, x t < L.u
  zero : ∀ t, L.B (x t) = 0 → x t = 0
  regular : ∀ t, x t = 0 → z t ≠ 0

namespace Loop

variable {L : Side} (f : Loop L) {t : ℝ}

theorem cx : Continuous f.x := continuous_iff_continuousAt.mpr fun t => (f.dx t).continuousAt
theorem cz : Continuous f.z := continuous_iff_continuousAt.mpr fun t => (f.dz t).continuousAt

theorem on_axis (hd : f.r t * L.B (f.x t) = 0) : f.x t = 0 :=
  f.zero _ ((mul_eq_zero.mp hd).resolve_left (f.speed t).ne')

theorem up (hx : f.x t = 0) (hz : f.z t < 0) : Slices.Up f.x t := by
  apply Slices.up_of_pos (f.dx t) hx
  rw [hx,L.atA]
  exact mul_pos (f.speed _) (sub_pos.mpr (exp_lt_one_iff.mpr hz))

theorem down (hx : f.x t = 0) (hz : 0 < f.z t) : Slices.Up (fun u => -f.x u) t := by
  apply Slices.up_of_pos (f.dx t).neg (neg_eq_zero.mpr hx)
  rw [hx,L.atA]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (f.speed _) (sub_neg.mpr (one_lt_exp_iff.mpr hz)))

theorem increasing {a b : ℝ} (hab : a < b) (hp : ∀ t ∈ Ioo a b, 0 < f.x t) :
    f.z a < f.z b := by
  apply rise hab f.cz.continuousOn
  exact fun t ht => ⟨_,mul_pos (f.speed _) (L.pos _ ⟨hp t ht,f.bound t⟩),f.dz t⟩

theorem lowest (h : ∀ u, f.z t ≤ f.z u) : f.x t = 0 ∧ f.z t < 0 := by
  have hm : IsLocalMin f.z t := Eventually.of_forall h
  have hx := f.on_axis (hm.hasDerivAt_eq_zero (f.dz t))
  refine ⟨hx,(f.regular t hx).lt_or_gt.resolve_right (fun hz => ?_)⟩
  obtain ⟨a,ha,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (f.down hx hz).1
  exact (f.increasing ha (fun _ hu => neg_neg_iff_pos.mp (hh hu))).not_ge (h a)

theorem highest (h : ∀ u, f.z u ≤ f.z t) : f.x t = 0 ∧ 0 < f.z t := by
  have hm : IsLocalMax f.z t := Eventually.of_forall h
  have hx := f.on_axis (hm.hasDerivAt_eq_zero (f.dz t))
  refine ⟨hx,(f.regular t hx).lt_or_gt.resolve_left (fun hz => ?_)⟩
  obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (f.up hx hz).2
  exact (f.increasing hb (fun _ hu => hh hu)).not_ge (h b)

end Loop

end Lienard.Pairing
end PositiveCycles
