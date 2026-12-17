/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Side
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A normalized primitive of the divergence along one arc -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

theorem V_sub (c z w : ℝ) : V c w - V c z = -c * (Z c w - Z c z) := by
  have hd (s : ℝ) : HasDerivAt (fun v => V c v + c * Z c v) 0 s := by
    convert! (dV c s).add ((dZ c s).const_mul c) using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) w z
  linarith

namespace Arc
variable {L : Side} (f : Arc L) {t : ℝ}

def density (s : ℝ) := f.r s * deriv L.A (f.x s)
def I := prim f.a f.density
def c := f.I f.b / (f.z f.b - f.z f.a)
def H (s : ℝ) := f.c * (f.z s - f.z f.a) - f.I s
def Q (s : ℝ) := L.q f.c (f.x s)
def K (s : ℝ) := L.σ * f.H s

theorem dI (ht : t ∈ Icc f.a f.b) : HasDerivAt f.I (f.density t) t := by
  let U := f.x ⁻¹' Ioo L.l L.u
  have ho : IsOpen U := isOpen_Ioo.preimage f.cx
  have hU : Icc f.a f.b ⊆ U := fun _ hs => f.inside hs
  have hc : ContinuousOn f.density U :=
    f.cont.continuousOn.mul ((L.smoothA.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp
      f.cx.continuousOn (fun _ hx => hx))
  have hi := (hc.mono ((ordConnected_Icc.uIcc_subset
    (left_mem_Icc.mpr f.length.le) ht).trans hU)).intervalIntegrable (μ := MeasureTheory.volume)
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter ho t (hU ht)) (hc.continuousAt (ho.mem_nhds (hU ht)))

theorem dH (ht : t ∈ Icc f.a f.b) : HasDerivAt f.H (-(f.r t * f.Q t)) t := by
  convert! (((f.dz t).sub_const (f.z f.a)).const_mul f.c).sub (f.dI ht) using 1
  unfold Q Side.q density
  ring

theorem dK (ht : t ∈ Icc f.a f.b) :
    HasDerivAt f.K (-(f.r t * (L.σ * f.Q t))) t := by
  convert! (f.dH ht).const_mul L.σ using 1
  ring

theorem cK : ContinuousOn f.K (Icc f.a f.b) :=
  fun _ ht => (f.dK ht).continuousAt.continuousWithinAt

theorem cQ : ContinuousOn f.Q (Icc f.a f.b) := by
  have hm : MapsTo f.x (Icc f.a f.b) (Ioo L.l L.u) := fun _ ht => f.inside ht
  exact ((L.smoothA.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp
    f.cx.continuousOn hm).sub (continuousOn_const.mul
      (L.smoothB.continuousOn.comp f.cx.continuousOn hm))

@[simp] theorem H_start : f.H f.a = 0 := by simp [H,I,prim]

@[simp] theorem H_finish : f.H f.b = 0 := by
  have h := f.bottom.trans f.top
  rw [H,c,div_mul_cancel₀ _ (sub_pos.mpr h).ne',sub_self]

@[simp] theorem K_start : f.K f.a = 0 := by simp [K]
@[simp] theorem K_finish : f.K f.b = 0 := by simp [K]

theorem σ_ne (L : Side) : L.σ ≠ 0 := by
  intro h
  exact L.initial.ne (by rw [h,zero_mul])

theorem Q_start : L.σ * f.Q f.a < 0 := by
  simpa only [Q,Side.q,f.start,L.atB,mul_zero,sub_zero] using L.initial

end Arc

end Lienard
end PositiveCycles
