/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Rectangle
public import PositiveCycles.CenterDisk
public import PositiveCycles.Coverage.Oriented
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Stationary angular velocity cannot vanish off the only equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Spin
open Set Filter Topology Plane Focal Real

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

open Examples.Isolation

def rate (f : Field) (z w : Point) :=
  cross (w-z) (f.eval w) / radiusSq (w-z)

def critical (f : Field) (z w : Point) :=
  cross (w-z) (jac f w (f.eval w)) * radiusSq (w-z) -
    cross (w-z) (f.eval w) * (2 * inner₂ (w-z) (f.eval w))

theorem critical_cont (f : Field) (z : Point) : Continuous (critical f z) := by
  unfold critical cross jac radiusSq inner₂ Quad.slope Quad.dx Quad.dy Field.eval Quad.eval
  fun_prop

theorem rate_cont (f : Field) (z : Point) : ContinuousOn (rate f z) {w | w ≠ z} := by
  apply ContinuousOn.div
  · unfold cross Field.eval Quad.eval
    fun_prop
  · unfold radiusSq
    fun_prop
  exact fun _ hw => (radiusSq_pos (sub_ne_zero.mpr hw)).ne'

theorem critical_diff (hd : HasDerivAt γ (f.eval (γ t)) t) (hn : γ t ≠ z) :
    HasDerivAt (fun s => rate f z (γ s))
      (critical f z (γ t) / radiusSq (γ t-z)^2) t := by
  have hg : HasDerivAt (fun s => f.eval (γ s)) (jac f (γ t) (f.eval (γ t))) t :=
    (quad_deriv f.P hd).prodMk (quad_deriv f.Q hd)
  have hc := Examples.Flux.cross_deriv (hd.sub_const z) hg
  rw [show cross (f.eval (γ t)) (f.eval (γ t)) = 0 by simp [cross,mul_comm],zero_add] at hc
  have hr : HasDerivAt (fun s => radiusSq (γ s-z))
      (2 * inner₂ (γ t-z) (f.eval (γ t))) t := by
    convert ((Examples.vel_fst (hd.sub_const z)).pow 2).add
      ((Examples.vel_snd (hd.sub_const z)).pow 2) using 1
    · rfl
    unfold inner₂
    norm_num
    ring
  exact hc.fun_div hr (radiusSq_pos (sub_ne_zero.mpr hn)).ne'

theorem extremal (hc : C ∈ Nest f z) (hw : w ∈ C)
    (he : IsExtrOn (fun u => |rate f z u|) C w) : critical f z w = 0 := by
  obtain ⟨γ,h₀,hr,hd⟩ := hc.1.1.rebase hw
  have hg : MapsTo γ univ C := fun t _ => hr ▸ mem_range_self t
  have hm := (he.comp_of_mapsTo hg h₀).isLocalExtr univ_mem
  have hn : γ 0 ≠ z := fun h => hc.2.2.1 (h ▸ hg (mem_univ 0))
  have hp := (radiusSq_pos (sub_ne_zero.mpr hn)).ne'
  have hne : rate f z (γ 0) ≠ 0 := div_ne_zero
    (right_ne_zero_of_mul (orbit_rotation hc.1.1 hc.2 (hg (mem_univ 0))).ne') hp
  have h := critical_diff (hd 0) hn
  rw [← h₀]
  by_contra hzero
  apply div_ne_zero hzero (pow_ne_zero 2 hp)
  rcases hne.lt_or_gt with hneg | hpos
  · simpa only [neg_one_mul,neg_eq_zero] using
      hm.hasDerivAt_eq_zero ((hasDerivAt_abs_neg hneg).comp 0 h)
  · simpa only [one_mul] using hm.hasDerivAt_eq_zero ((hasDerivAt_abs_pos hpos).comp 0 h)

theorem no_stop (hf : Focus f z) (hn : w ≠ z) (hr : f.eval w ≠ 0)
    (hc : critical f z w = 0) : rate f z w ≠ 0 := by
  have hv := sub_ne_zero.mpr hn
  have hs := (radiusSq_pos hv).ne'
  intro hzero
  have he : cross (w-z) (f.eval w) = 0 :=
    Classical.byContradiction fun h => div_ne_zero h hs hzero
  have hl : (Examples.ChordZero.line 0 (w-z)).eval (f.eval w) = 0 := by
    simp only [Examples.ChordZero.line,Line.eval,Line.linear,cross,Prod.fst_zero,Prod.snd_zero] at he ⊢
    linarith only [he]
  obtain ⟨k,hk⟩ := Examples.ChordZero.along_line hv hl
  rw [zero_add] at hk
  have ht : k ≠ 0 := fun h => hr (by rwa [h,zero_smul] at hk)
  rw [critical,he,zero_mul,sub_zero,TwoMolecules.tangency_deriv hf.1 he hk] at hc
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht)
    (right_ne_zero_of_mul (hf.angular_sign hv).ne')) hs hc

end PositiveCycles.Spin
