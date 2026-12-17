/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Opening a double root, including a loss of degree -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Weighted

variable {f : Field}

/-- Add a multiple of x² times the common direction on the vertical axis.
The dividing line is fixed, even if the degree drops on it. -/
def opening (f : Field) : Field :=
  ⟨⟨0,0,0,f.P.yy,0,0⟩,⟨0,0,0,f.Q.yy,0,0⟩⟩

theorem Axial.opening_axial (d : Axial f) (t : ℝ) : Axial (pencil f (opening f) t) := by
  have hz (z : Point) (hx : z.1 = 0) (he : Equilibrium f z) :
      Equilibrium (pencil f (opening f) t) z := by
    rw [Equilibrium,eval_pencil,show f.eval z = 0 from he]
    simp [opening,Field.eval,Quad.eval,hx]
  refine ⟨hz _ rfl d.left,hz _ rfl d.right,?_,?_,?_⟩
  · simpa [pencil,Quad.pencil,opening] using d.normal
  · simpa [denom,pencil,Quad.pencil,opening] using d.positive
  · simpa [intercept,denom,pencil,Quad.pencil,opening] using d.cuts

theorem opening_effect (f : Field) (t : ℝ) :
    lead (pencil f (opening f) t) = lead f + t*f.P.yy ∧
    discriminant (pencil f (opening f) t) = discriminant f - 4*t*(f.P.yy*base f) := by
  let g := pencil f (opening f) t
  have hk : intercept g = intercept f := by simp [g,intercept,denom,pencil,Quad.pencil,opening]
  have hh : gradient g = gradient f := by
    simp [g,gradient,denom,pencil,Quad.pencil,opening]
    ring
  have h₂ : lead g = lead f + t*f.P.yy := by
    rw [lead,hh,lead]
    simp [g,pencil,Quad.pencil,opening]
    ring
  have h₁ : middle g = middle f := by
    rw [middle,hk,hh,middle]
    simp [g,pencil,Quad.pencil,opening]
  have h₀ : base g = base f := by
    rw [base,hk,base]
    simp [g,pencil,Quad.pencil,opening]
  refine ⟨h₂,?_⟩
  change discriminant g = _
  rw [discriminant,h₂,h₁,h₀,discriminant]
  ring

theorem small_nonzero (a b : ℝ) (hb : b ≠ 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t*b ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ha,zero_add]
    exact mul_ne_zero (show 0 < t from ht).ne' hb
  have hc : ContinuousAt (fun t : ℝ => a+t*b) 0 := by fun_prop
  exact (hc.eventually_ne (y := 0) (by simpa using ha)).filter_mono nhdsWithin_le_nhds

theorem Axial.near (d : Axial f) (hd : 0 ≤ discriminant f) : NearFour f 0 e₂ := by
  apply mem_closure_of_tendsto (pencil_tendsto f (opening f))
  filter_upwards [self_mem_nhdsWithin,small_nonzero (lead f) _ d.normal] with t ht hn
  have dt := d.opening_axial t
  refine ⟨dt.four ?_ ?_,dt.left,dt.right⟩
  · rwa [(opening_effect f t).1]
  · rw [(opening_effect f t).2]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos (by norm_num) (show 0 < t from ht))
      d.sign).trans_le hd)

theorem negative (d : Axial f) (hp : PairPersists f 0) (hq : PairPersists f e₂) :
    discriminant f < 0 ∧ lead f * f.P.yy < 0 := by
  have hd : discriminant f < 0 := lt_of_not_ge (fun h => away hp hq (d.near h))
  have h : 0 < lead f * base f := by
    unfold discriminant at hd
    linarith only [hd,sq_nonneg (middle f)]
  have he : lead f * f.P.yy * (base f)^2 < 0 := by
    convert mul_neg_of_pos_of_neg h d.sign using 1
    ring
  exact ⟨hd,neg_of_mul_neg_left he (sq_nonneg _)⟩

end Plane
end PositiveCycles
