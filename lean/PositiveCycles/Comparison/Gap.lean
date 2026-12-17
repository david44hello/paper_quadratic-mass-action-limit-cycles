/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Arc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Signed logarithm of the gap between two half-squares -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Real
open Turns (half)
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}
variable {B T : ℝ} {X Y Z : ℝ → ℝ}

structure Spread (W : Wing C) (b B σ : ℝ) (x X : ℝ → ℝ) : Prop where
  inner : Motion W b σ x
  outer : Motion W B σ X
  longer : b < B
  strict : ∀ t ∈ Icc 0 b, x t < X t

def growth (σ : ℝ) (x X : ℝ → ℝ) (r : ℝ) := σ * log (half X r - half x r)

namespace Spread
variable (g : Spread W b B σ x X)
include g

theorem sum (hr : r ∈ Ico 0 b) : 0 < X r + x r :=
  add_pos (g.outer.positive _ ⟨hr.1,hr.2.trans g.longer⟩) (g.inner.positive _ hr)

theorem gap (hr : r ∈ Ico 0 b) : 0 < half X r - half x r := by
  have h := mul_pos (sub_pos.mpr (g.strict _ (Ico_subset_Icc_self hr))) (g.sum hr)
  unfold half
  linarith only [h]

theorem continuous : ContinuousOn (growth σ x X) (Ico 0 b) := by
  have h₁ : ContinuousOn (half X) (Ico 0 b) :=
    ((g.outer.cont.mono (Ico_subset_Icc_self.trans
      (Icc_subset_Icc_right g.longer.le))).pow 2).div_const _
  have h₂ : ContinuousOn (half x) (Ico 0 b) :=
    ((g.inner.cont.mono Ico_subset_Icc_self).pow 2).div_const _
  exact continuousOn_const.mul ((h₁.sub h₂).log (fun r hr => (g.gap hr).ne'))

theorem rate (hr : r ∈ Ioo 0 b) :
    HasDerivAt (growth σ x X) (2*W.D r/(X r+x r)) r := by
  have hi : r ∈ Ico 0 b := ⟨hr.1.le,hr.2⟩
  have hh := (g.outer.deriv _ ⟨hr.1,hr.2.trans g.longer⟩).sub (g.inner.deriv _ hr)
  have he : σ^2 = 1 := by rcases g.inner.sign with h|h <;> rw [h] <;> norm_num
  convert! (hh.log (g.gap hi).ne').const_mul σ using 1
  simp only [Pi.sub_apply,← mul_div_assoc]
  rw [div_eq_div_iff (g.sum hi).ne' (g.gap hi).ne']
  unfold half
  linear_combination -W.D r * ((X r)^2 - (x r)^2) * he

theorem along_level {i j a c : ℝ} (hy : Lienard.Sync i j a c id W.A y)
    (ht : t ∈ Ioo i j) (hb : y t ∈ Ioo 0 b) (hd : W.D (y t) ≠ 0) :
    HasDerivAt (growth σ x X ∘ y) (2/(X (y t)+x (y t))) t := by
  have hi : y t ∈ Icc 0 W.M := ⟨hb.1.le,hb.2.le.trans g.inner.extent.2⟩
  obtain ⟨d,he,hm⟩ := hy.derivative ht (hasDerivAt_id t) (W.dA _ hi) hd
  convert (g.rate hb).comp t he using 1
  rw [div_mul_eq_mul_div,mul_assoc,hm,mul_one]

end Spread

namespace Layers
variable {a c : ℝ} (d : Layers W l h a c x X) (p : Turn W l h x m) (q : Turn W a c X n)
include d p q

theorem spreadU : Spread W (x m) (X n) 1 p.U q.U :=
  ⟨p.motionU,q.motionU,d.extent p q,fun _ hr => (d.wider p q hr).1⟩

theorem spreadV : Spread W (x m) (X n) (-1) p.V q.V :=
  ⟨p.motionV,q.motionV,d.extent p q,fun _ hr => (d.wider p q hr).2⟩

end Layers

end Comparison
end PositiveCycles
