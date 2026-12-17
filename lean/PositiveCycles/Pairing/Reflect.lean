/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Sides
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-! # The two oriented loops of a periodic trajectory -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

namespace Orientation

variable {l a r : ℝ} {F g : ℝ → ℝ} (o : Orientation l a r F g)

variable {u z rate : ℝ → ℝ} {T : ℝ} (h : Curve l a r F g u z rate T)

include o in
theorem vanishes {x : ℝ} (hx : x ∈ Ioo l r) (hz : g x = 0) : x = a := by
  by_contra hn
  have he := o.strip.restoring x hx hn
  simp [hz] at he

def forward : Loop o.plus where
  x t := u t - a
  z := z
  r := rate
  T := T
  period := h.period
  periodicX := h.periodicU.comp (fun x => x-a)
  periodicZ := h.periodicZ
  speed := h.positive_rate
  cont := h.continuous_rate
  dx t := by simpa only [plus,add_sub_cancel] using! (h.du t).sub_const a
  dz t := by simpa only [plus,add_sub_cancel] using! h.dz t
  bound t := sub_lt_sub_right (h.inside t).2 a
  zero t he := by
    simp only [plus,add_sub_cancel] at he
    exact sub_eq_zero.mpr (o.vanishes (h.inside t) he)
  regular t he hn := h.regular t (Prod.ext (sub_eq_zero.mp he) hn)

def backward : Loop o.minus where
  x t := a-u (0-t)
  z t := z (0-t)
  r t := rate (0-t)
  T := T
  period := h.period
  periodicX := (h.periodicU.const_sub 0).comp (fun x => a-x)
  periodicZ := h.periodicZ.const_sub 0
  speed t := h.positive_rate _
  cont := h.continuous_rate.comp (continuous_const.sub continuous_id)
  dx t := by
    have hd := ((h.du (0-t)).comp t ((hasDerivAt_id' t).const_sub 0)).const_sub a
    simpa only [minus,sub_sub_cancel,Function.comp_def,mul_neg_one,neg_neg] using! hd
  dz t := by
    have hd := (h.dz (0-t)).comp t ((hasDerivAt_id' t).const_sub 0)
    simpa only [minus,sub_sub_cancel,Function.comp_def,mul_neg,mul_one] using! hd
  bound t := sub_lt_sub_left (h.inside (0-t)).1 a
  zero t he := by
    simp only [minus,sub_sub_cancel,neg_eq_zero] at he
    exact sub_eq_zero.mpr (o.vanishes (h.inside (0-t)) he).symm
  regular t he hn := h.regular (0-t) (Prod.ext (sub_eq_zero.mp he).symm hn)

theorem same_heights : range (o.forward h).z = range (o.backward h).z := by
  change range z = range (fun t => z (0-t))
  ext w
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨0-t,by simp⟩
  · rintro ⟨t,rfl⟩
    exact ⟨0-t,rfl⟩

end Orientation

end Lienard.Pairing
end PositiveCycles
