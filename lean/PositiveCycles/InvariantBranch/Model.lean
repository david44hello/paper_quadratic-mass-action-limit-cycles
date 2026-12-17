/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An affine damping factor with its zero beyond the equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

/-- The equilibrium is at 1, and b is the zero of the damping factor.
The restoring term is positive to the right wherever h is positive. -/
structure Model where
  b : ℝ
  α : ℝ
  p : ℝ
  u : ℝ
  beyond : 1 < b
  good : 0 < p

namespace Model

variable (m : Model) {x y : ℝ}

def h (x : ℝ) := m.p + m.u*(x-m.b)
def w (x : ℝ) := Real.exp (m.α * Real.log x)
def D (x : ℝ) := m.w x * (x-m.b) / x
def B (x : ℝ) := m.w x ^ 2 * (x-1) * m.h x / x
def A (x : ℝ) := ∫ t in (1:ℝ)..x, m.D t
def G (x : ℝ) := ∫ t in (1:ℝ)..x, m.B t
def K (x : ℝ) := m.w x * m.h x * (x-1) / (x-m.b)
def W (x : ℝ) := m.b - m.α * (x-m.b)

theorem bpos : 0 < m.b := zero_lt_one.trans m.beyond
theorem wp (x : ℝ) : 0 < m.w x := Real.exp_pos _

theorem dw (hx : 0 < x) : HasDerivAt m.w (m.w x * (m.α*x⁻¹)) x :=
  ((Real.hasDerivAt_log hx.ne').const_mul m.α).exp

theorem cD (hx : 0 < x) : ContinuousAt m.D x :=
  ((m.dw hx).continuousAt.mul (continuousAt_id.sub continuousAt_const)).div continuousAt_id hx.ne'

theorem cB (hx : 0 < x) : ContinuousAt m.B x := by
  have hc : Continuous m.h := by unfold h; fun_prop
  exact ((((m.dw hx).continuousAt.pow 2).mul
    (continuousAt_id.sub continuousAt_const)).mul hc.continuousAt).div continuousAt_id hx.ne'

theorem primitive_deriv {F : ℝ → ℝ} (hc : ∀ t, 0 < t → ContinuousAt F t) (hx : 0 < x) :
    HasDerivAt (fun s => ∫ t in (1:ℝ)..s, F t) (F x) x := by
  have hi : ContinuousOn F (uIcc 1 x) := fun t ht =>
    (hc t ((lt_min zero_lt_one hx).trans_le ht.1)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc x hx) (hc _ hx)

theorem dA (hx : 0 < x) : HasDerivAt m.A (m.D x) x :=
  primitive_deriv (fun _ => m.cD) hx

theorem dG (hx : 0 < x) : HasDerivAt m.G (m.B x) x :=
  primitive_deriv (fun _ => m.cB) hx

theorem K_eq (hx : 0 < x) : m.B x / m.D x = m.K x := by
  have hw := (m.wp x).ne'
  unfold B D K
  rw [div_div_div_cancel_right₀ hx.ne']
  rw [sq,mul_assoc,mul_assoc,← mul_assoc (m.w x) (x-1),mul_div_mul_left _ _ hw]
  ring

/-- A first integral for the scalar primitive. Keeping the factor α(α+1)
also gives a valid identity at the two logarithmic exponents. -/
theorem level (hx : 0 < x) (hy : 0 < y) (he : m.A x = m.A y) :
    m.w x * m.W x = m.w y * m.W y := by
  let f := fun z => m.w z * m.W z + (m.α*(m.α+1))*m.A z
  have hd (z) (hz : 0 < z) : HasDerivAt f 0 z := by
    have hh : HasDerivAt m.W (-(m.α*1)) z :=
      (((hasDerivAt_id' z).sub_const m.b).const_mul m.α).const_sub m.b
    convert! ((m.dw hz).mul hh).add ((m.dA hz).const_mul (m.α*(m.α+1))) using 1
    unfold W D
    field_simp
    ring
  have hc : EqOn f (fun _ => f y) (Ioi 0) := by
    apply isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) _ hy rfl
    intro z hz
    exact (hd z hz).deriv.trans (hasDerivAt_const z (f y)).deriv.symm
  have hh : f x = f y := hc hx
  unfold f at hh
  rw [he] at hh
  exact add_right_cancel hh

end Model

end InvariantBranch
end PositiveCycles
