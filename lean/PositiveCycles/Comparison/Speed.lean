/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Heights
public import PositiveCycles.Turns.Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Speed on an inverse leg and the derivative of its half-square -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Lienard
open Turns (half)
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}

structure Motion (W : Wing C) (b σ : ℝ) (w : ℝ → ℝ) : Prop where
  extent : b ∈ Ioc 0 W.M
  sign : σ = 1 ∨ σ = -1
  cont : ContinuousOn w (Icc 0 b)
  positive : ∀ t ∈ Ico 0 b, 0 < w t
  stop : w b = 0
  deriv : ∀ t ∈ Ioo 0 b, HasDerivAt (half w) (σ*w t*W.D t - W.B t) t
  order : ∀ r ∈ Icc 0 b, ∀ s ∈ Icc 0 b, r < s → W.A r = W.A s → w s < w r

namespace Turn

variable (p : Turn W l h x m)

def U (t : ℝ) := p.upper t+C+W.A t
def V (t : ℝ) := -(p.lower t+C+W.A t)

include p

theorem U_pos (ht : t ∈ Ico 0 (x m)) : 0 < p.U t := by
  have h₁ := Ico_subset_Icc_self ht
  have he := p.upper_anti h₁ (right_mem_Icc.mpr p.extent.1.le) ht.2
  rw [p.joint.2] at he
  have hh := p.pos (show p.upper t ∈ Ioc m h from ⟨he,(p.hi.into h₁).2⟩)
  rwa [speed,p.xhi h₁] at hh

theorem V_pos (ht : t ∈ Ico 0 (x m)) : 0 < p.V t := by
  have h₁ := Ico_subset_Icc_self ht
  have he := p.lower_mono h₁ (right_mem_Icc.mpr p.extent.1.le) ht.2
  rw [p.joint.1] at he
  have hh := p.neg (show p.lower t ∈ Ico l m from ⟨(p.lo.into h₁).1,he⟩)
  rw [speed,p.xlo h₁] at hh
  exact neg_pos.mpr hh

theorem inverse_deriv {i j : ℝ} (hs : Sync 0 (x m) i j id x y)
    (ht : t ∈ Ioo 0 (x m)) (hy : y t ∈ Ioo l h) (hn : y t+C+W.A t ≠ 0) :
    ∃ e, HasDerivAt (fun r => y r+C+W.A r) e t ∧
      (y t+C+W.A t)*e = (y t+C+W.A t)*W.D t-W.B t := by
  have h₁ : x (y t) = t := hs.eq _ (Ioo_subset_Icc_self ht)
  have hb := W.positive _ (p.leg.inside _ hy)
  have hd := p.leg.slope _ hy
  rw [h₁] at hd hb
  obtain ⟨e,he,hk⟩ := hs.derivative ht (hasDerivAt_id t) hd
    (div_ne_zero (neg_ne_zero.mpr hn) hb.ne')
  have hm : t ∈ Icc 0 W.M := ⟨ht.1.le,ht.2.le.trans p.extent.2⟩
  refine ⟨_,(he.add_const C).add (W.dA t hm),?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff hb.ne',one_mul] at hk
  linarith only [hk]

theorem derivU (ht : t ∈ Ioo 0 (x m)) :
    HasDerivAt (half p.U) (p.U t*W.D t - W.B t) t := by
  have h₁ := Ioo_subset_Icc_self ht
  have hl := (p.hi.into h₁).1
  have he := p.upper_anti (left_mem_Icc.mpr p.extent.1.le) h₁ ht.1
  rw [p.ends.2] at he
  obtain ⟨e,hd,hk⟩ := p.inverse_deriv p.hi ht ⟨p.inside.1.trans_le hl,he⟩
    (p.U_pos ⟨ht.1.le,ht.2⟩).ne'
  rw [U,← hk]
  convert! (hd.pow 2).div_const 2 using 1
  norm_num
  ring

theorem derivV (ht : t ∈ Ioo 0 (x m)) :
    HasDerivAt (half p.V) (-p.V t*W.D t - W.B t) t := by
  have h₁ := Ioo_subset_Icc_self ht
  have hl := (p.lo.into h₁).2
  have he := p.lower_mono (left_mem_Icc.mpr p.extent.1.le) h₁ ht.1
  rw [p.ends.1] at he
  obtain ⟨e,hd,hk⟩ := p.inverse_deriv p.lo ht ⟨he,hl.trans_lt p.inside.2⟩
    (neg_pos.mp (p.V_pos ⟨ht.1.le,ht.2⟩)).ne
  rw [V,neg_neg,← hk]
  convert! (hd.neg.pow 2).div_const 2 using 1
  norm_num
  ring

end Turn

end Comparison
end PositiveCycles
