/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Eleven
public import PositiveCycles.Examples.Chart
public import PositiveCycles.Examples.Multiplier
public import PositiveCycles.Inputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Numerical margins and coordinates of both annuli -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Examples

theorem balance {a : ℝ} (ha : 0 < a) : -μ*a + 24*a^2 = 0 ↔ a = μ/24 := by
  rw [show -μ*a + 24*a^2 = a*(24*a-μ) by ring,mul_eq_zero,or_iff_right ha.ne']
  constructor <;> intro he <;> linarith

theorem level_bounds {u v L : ℝ} (hr : rSq u v ≤ R^2) (he : energy u v = L) :
    1000*L/1001 ≤ rSq u v ∧ rSq u v ≤ 1000*L/999 := by
  subst L
  by_cases hp : 0 < rSq u v
  · have hh := abs_lt.mp (estimates u v hp hr).1
    constructor <;> linarith
  have hz : rSq u v ≤ 0 := le_of_not_gt hp
  unfold rSq at hz
  have hu : u = 0 := by nlinarith [sq_nonneg v]
  have hv : v = 0 := by nlinarith [sq_nonneg u]
  norm_num [hu,hv,energy,rSq]

theorem numerical {u v : ℝ} (h : AnnulusUV u v) :
    (energy u v = μ/32 → energyRate u v / rSq u v / μ ≤ -1+24000/(32*999)+1/20) ∧
    (energy u v = μ/16 → -1+24000/(16*1001)-1/20 ≤ energyRate u v / rSq u v / μ) ∧
    μ*(-1+48000/(32*1001)-1/20) ≤ modifiedDiv u v ∧
    (-1+24000/(32*999)+1/20 : ℝ) < 0 ∧ (0 : ℝ) < -1+24000/(16*1001)-1/20 ∧
    μ/3 < μ*(-1+48000/(32*1001)-1/20) := by
  have he := abs_lt.mp (estimates u v h.pos h.2.2).2.2.1
  obtain ⟨hu,hv⟩ := coords R_pos.le h.2.2
  refine ⟨?_,?_,?_,by norm_num,by norm_num,by linarith [mu_pos]⟩
  · intro hh
    rw [div_le_iff₀ mu_pos,div_le_iff₀ h.pos]
    have hb := h.sandwich.2
    rw [hh] at hb
    linarith only [he.2,mul_le_mul_of_nonneg_right hb h.pos.le]
  · intro hh
    rw [le_div_iff₀ mu_pos,le_div_iff₀ h.pos]
    have hb := h.sandwich.1
    rw [hh] at hb
    linarith only [he.1,mul_le_mul_of_nonneg_right hb h.pos.le]
  · linarith only [(abs_lt.mp (Bounds.div_bound hu hv)).1,h.sandwich.1,h.1]

theorem reflection :
    reflect p = q ∧ reflect q = p ∧ (∀ z w : Point,
    HasDerivAt (fun t : ℝ => reflect (z+t • w)) (-w) 0) ∧
    (saddle.1-1,saddle.2-saddle.1-1) = (offset,offset) ∧
    ((reflect saddle).1-1,(reflect saddle).2-(reflect saddle).1-1) = (1-offset,-offset) := by
  refine ⟨by norm_num [reflect,p,q],by norm_num [reflect,p,q],?_,?_,?_⟩
  · intro z w
    have hd : HasDerivAt (fun t : ℝ => z+t • w) w 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
    exact ((vel_fst hd).const_sub 3).prodMk ((vel_snd hd).const_sub 5)
  · apply Prod.ext <;> simp only [saddle] <;> ring
  · apply Prod.ext <;> simp only [reflect,saddle] <;> ring

theorem coordinates (z : Point) (h : Annulus z) :
    1-R ≤ z.1 ∧ 2*z.1-z.2 ≤ 2*R ∧ 2-R ≤ (reflect z).1 ∧
    2*(reflect z).1-(reflect z).2 ≤ 1+2*R ∧
    toLocal (reflect z) = (2-z.1,1-2*z.1+z.2) := by
  obtain ⟨hx,hy⟩ := annulus_coords h
  rw [abs_le] at hx hy
  refine ⟨by linarith,hy.2,?_,?_,?_⟩
  · simp only [reflect]; linarith
  · simp only [reflect]; linarith
  · apply Prod.ext <;> simp only [toLocal,reflect] <;> ring

theorem determinant (k : ℝ) : cross (push k (1,0)) (push k (0,1)) = 1 / B k := by
  simp [cross,push]

end ExampleLinks
end PositiveCycles
