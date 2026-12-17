/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Roots
public import PositiveCycles.Cherkas.Energy
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Quartic levels without division by the restoring polynomial -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Balance

open Cherkas

def level (f : Field) (c x : ℝ) := W2 f x * R f x - c * W4 f x

/-- The factor a keeps the sign test unchanged on the negative half-line. -/
def test (f : Field) (a c k x : ℝ) :=
  k*a*((primitive f x)^2/2 - c*potential f a x)

variable {f : Field} {p q : Point} {a c k u v x : ℝ}

theorem test_deriv (hf : Plane.Canonical f p q) (hx : 0 < a*x) (c k : ℝ) :
    HasDerivAt (test f a c k) (k * level f c x * (a/x) * (H f x)^2) x := by
  have hn := right_ne_zero_of_mul hx.ne'
  convert! ((((primitive_deriv hf hn).pow 2).div_const 2).sub
    ((potential_deriv f hx).const_mul c)).const_mul (k*a) using 1
  norm_num
  unfold level primitive damp force
  ring

theorem test_mono (hf : Plane.Canonical f p q)
    (hs : ∀ x, 0 < a*x → 0 ≤ k*level f c x) (hu : 0 < a*u) (hv : 0 < a*v) :
    MonotoneOn (test f a c k) (Icc u v) := by
  have hi (x : ℝ) (hx : x ∈ Icc u v) : 0 < a*x := by
    rcases lt_or_ge a 0 with ha|ha
    · exact hv.trans_le (mul_le_mul_of_nonpos_left hx.2 ha.le)
    · exact hu.trans_le (mul_le_mul_of_nonneg_left hx.1 ha)
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x => k * level f c x * (a/x) * (H f x)^2) (convex_Icc _ _)
    (fun x hx => (test_deriv hf (hi x hx) _ _).continuousAt.continuousWithinAt)
    (fun x hx => (test_deriv hf (hi x (interior_subset hx)) _ _).hasDerivWithinAt)
  intro x hx
  have he := hi x (interior_subset hx)
  exact mul_nonneg (mul_nonneg (hs x he) (div_pos_iff.mpr (mul_pos_iff.mp he)).le)
    (sq_nonneg _)

/-- At level zero local constancy of the squared primitive would force the
primitive to vanish near a point with nonzero derivative. -/
theorem not_flat (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (hk : k ≠ 0) (hu : u < a) (hv : a < v)
    (hm : MonotoneOn (test f a 0 k) (Icc u v))
    (he : primitive f u = primitive f v) : False := by
  have hn := focus_ne hf.1 ha
  have ht : test f a 0 k v = test f a 0 k u := by simp [test,he]
  have h := hu.trans hv
  have hc : test f a 0 k =ᶠ[𝓝 a] fun _ => test f a 0 k u := by
    filter_upwards [Icc_mem_nhds hu hv] with t hmem
    exact le_antisymm ((hm hmem (right_mem_Icc.mpr h.le) hmem.2).trans_eq ht)
      (hm (left_mem_Icc.mpr h.le) hmem hmem.1)
  have hz : primitive f =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hc,eventually_ne_nhds hn,
      (damp_cont f hn).eventually_ne (damp_ne hf ha)] with t ht' hn' hd
    have h₁ : HasDerivAt (test f a 0 k) (k*a*(primitive f t*damp f t)) t := by
      unfold test
      simp only [zero_mul,sub_zero]
      convert! (((primitive_deriv hf.1 hn').pow 2).div_const 2).const_mul (k*a) using 1
      simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
      ring
    have he' := h₁.unique ((hasDerivAt_const t (test f a 0 k u)).congr_of_eventuallyEq ht')
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (mul_ne_zero hk hn))).resolve_right hd
  exact damp_ne hf ha ((primitive_deriv hf.1 hn).unique
    ((hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq hz))

end Balance
end PositiveCycles
