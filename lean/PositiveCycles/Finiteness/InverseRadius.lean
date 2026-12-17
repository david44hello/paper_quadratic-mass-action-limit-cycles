/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.SignedSpeed
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A single smooth profile on the signed line -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

structure Coord (f : Field) (a : ℝ) where
  e : ℝ ≃o ℝ
  val : ∀ t, e t = signed f a t
  cont : Continuous (speed f a)
  diff : ∀ t, 0 < speed f a t ∧ HasDerivAt (signed f a) (speed f a t) t
  nz : a ≠ 0
  prim : ∀ t, HasDerivAt (fun w => primitive f (X a w)) (D f a t) t

theorem coordinate (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (ho : Occupied f z) (hb : 0 < f.Q.xy) : Nonempty (Coord f z.1) := by
  obtain ⟨hc,hd⟩ := smooth_radius hf hz ho
  have h : Continuous (signed f z.1) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).2.continuousAt
  have hm : StrictMono (signed f z.1) := by
    intro t u htu
    exact Lienard.rise htu h.continuousOn (fun t _ => ⟨_,hd t⟩)
  have h₁ : Tendsto (signed f z.1) atTop atTop := by
    refine (far_end hf (at_focus hz) hb).1.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (ite_eq_right (not_lt.mpr ht)).symm
  have h₂ : Tendsto (signed f z.1) atBot atBot := by
    refine (tendsto_neg_atTop_atBot.comp (zero_end hf (at_focus hz)).1).congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    exact (ite_eq_left ht).symm
  have hn := focus_ne hf (at_focus hz)
  exact ⟨⟨hm.orderIsoOfSurjective _ (h.surjective h₁ h₂),fun _ => rfl,hc,hd,hn,
    F_deriv hf hn⟩⟩

namespace Coord
variable (c : Coord f a)

theorem unsign (t : ℝ) : c.e.symm (signed f a t) = t := by
  rw [← c.val,c.e.symm_apply_apply]

theorem inv (r : ℝ) : HasDerivAt c.e.symm (speed f a (c.e.symm r))⁻¹ r := by
  have hh := c.diff (c.e.symm r)
  apply hh.2.of_local_left_inverse (c.e.symm.continuous.continuousAt) hh.1.ne'
  exact Eventually.of_forall fun y => by rw [← c.val,c.e.apply_symm_apply]

def profile (r : ℝ) := primitive f a - primitive f (X a (c.e.symm r))
def back (r : ℝ) := c.profile (-r)

theorem start : c.profile 0 = 0 := by
  have he : c.e.symm 0 = 0 := by simpa using c.unsign 0
  simp [profile,he]

theorem hd (r : ℝ) :
    HasDerivAt c.profile (-D f a (c.e.symm r)/speed f a (c.e.symm r)) r := by
  have h := ((c.prim (c.e.symm r)).comp r (c.inv r)).const_sub (primitive f a)
  rw [neg_div,div_eq_mul_inv]
  exact h

theorem back_hd (r : ℝ) :
    HasDerivAt c.back (-deriv c.profile (-r)) r := by
  rw [(c.hd _).deriv]
  convert! (c.hd (-r)).comp r (hasDerivAt_id' r).neg using 1
  ring

theorem contD (c : Coord f a) : Continuous (D f a) := by
  have hc : Continuous (fun t => H f (X a t)) :=
    continuous_iff_continuousAt.mpr fun t => (weight_deriv f c.nz t).continuousAt
  have hw : Continuous (W2 f) := by unfold W2; fun_prop
  exact (hw.comp (show Continuous (X a) by unfold X; fun_prop)).mul hc

theorem smooth : Continuous (deriv c.profile) := by
  have he : deriv c.profile = fun r => -D f a (c.e.symm r)/speed f a (c.e.symm r) :=
    funext fun r => (c.hd r).deriv
  rw [he]
  exact ((c.contD.comp c.e.symm.continuous).neg).div
    (c.cont.comp c.e.symm.continuous) (fun r => (c.diff _).1.ne')

theorem smooth_back : Continuous (deriv c.back) := by
  have he : deriv c.back = fun r => -deriv c.profile (-r) :=
    funext fun r => (c.back_hd r).deriv
  rw [he]
  exact (c.smooth.comp continuous_neg).neg

end Coord

end PositiveCycles.Profiles
