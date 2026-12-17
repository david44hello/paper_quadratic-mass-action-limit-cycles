/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Chart
public import PositiveCycles.InvariantBranch.Factors
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Inversion when the damping zero lies between the focus and the invariant line -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Examples
variable {f : Field} {a t : ℝ}

theorem reciprocal (hn : Normal f) (ha : a ≠ 0) (he : Equilibrium f (a,0))
    (ht : damping f t = 0) (hp : 0 < rest f a t) (hnt : t ≠ 0) (hb : 1 < a/t) (hc : f.Q.y ≠ 0) :
    Nonempty (Chart f a) := by
  let c := f.Q.y
  have hc' : c ≠ 0 := hc
  let m : Model := ⟨a/t,f.Q.yy-1,(a/t)*rest f a t/c^2,-a*(f.Q.x+f.Q.xx*a)/c^2,hb,
    div_pos (mul_pos (zero_lt_one.trans hb) hp) (sq_pos_of_ne_zero hc')⟩
  have h (x : ℝ) (hx : x ≠ 0) : m.h (a/x) = (a/x)*rest f a x/c^2 := by
    simp only [m,Model.h,rest]
    field_simp
    ring
  obtain ⟨σ,hσ,hs⟩ := orient c hc'
  have hpos (z : Point) (hz : 0 < a*z.1) : 0 < a/z.1 := div_pos_iff.mpr (mul_pos_iff.mp hz)
  refine ⟨⟨m,fun z => a/z.1,fun z => -(a/z.1)*z.2/c,fun z => c/(a/z.1),hpos,?_,
    ⟨σ,hσ,?_⟩,?_,div_self ha,by simp,?_⟩⟩
  · intro z hz hv
    rw [h _ (right_ne_zero_of_mul hz.ne')]
    exact div_pos (mul_pos (hpos z hz) hv) (sq_pos_of_ne_zero hc')
  · intro z hz
    rw [← mul_div_assoc]
    exact div_pos hs (hpos _ hz)
  · intro z w hz hw hx hy
    have h₁ := right_ne_zero_of_mul hz.ne'
    have h₂ := right_ne_zero_of_mul hw.ne'
    have h₃ := (div_eq_div_iff h₁ h₂).mp hx
    rw [hx] at hy
    exact Prod.ext (mul_left_cancel₀ ha h₃).symm
      (mul_left_cancel₀ (neg_ne_zero.mpr (hpos w hw).ne') ((div_left_inj' hc').mp hy))
  · intro γ u hz hd
    have hx := right_ne_zero_of_mul hz.ne'
    have hv : HasDerivAt (fun v => a/(γ v).1) (-(a/(γ u).1)*(γ u).2) u := by
      convert! (hasDerivAt_const u a).div (vel_fst hd) hx using 1
      simp only [Field.eval]
      rw [hn]
      field_simp
      ring
    constructor
    · convert! hv using 1
      field_simp
    · convert! (hv.neg.mul (vel_snd hd)).div_const c using 1
      simp only [Pi.neg_apply,Field.eval,Model.vertical,h _ hx,second ha he]
      dsimp only [m]
      have hD := left_damping (a := a) ht hnt hx
      have hB : damping f (γ u).1 = c * (a/(γ u).1-a/t)/(a/(γ u).1) := by
        apply (eq_div_iff (hpos _ hz).ne').mpr
        rw [mul_comm]
        exact hD
      rw [hB]
      dsimp only [c]
      field_simp
      ring

end InvariantBranch
end PositiveCycles
