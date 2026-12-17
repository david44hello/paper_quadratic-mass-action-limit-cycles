/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Jump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Uniform bounds for the logarithm of a secant slope -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

theorem Arc.le (h : Arc k T m u v) (ht : t ∈ Icc T m) : half u t ≤ half v t := by
  have hd : AntitoneOn (gap v u) (Icc T m) := by
    apply dec (h.down.ch.sub h.up.ch)
    intro x hx
    refine ⟨_,?_,(h.dv x hx).sub (h.du x hx)⟩
    linarith only [h.pu _ (Ioo_subset_Ico_self hx),h.pv _ (Ioo_subset_Ico_self hx)]
  have hh := hd ht (right_mem_Icc.mpr h.length.le) ht.2
  rwa [gap,gap,h.down.end_half,h.up.end_half,sub_zero,sub_nonneg] at hh

namespace Jump
variable (j : Jump k T M)

theorem nonneg (ht : t ∈ Icc T j.i) : 0 ≤ j.S t := by
  have hm : AntitoneOn j.S (Icc T j.i) := by
    apply dec j.cs
    intro x hx
    refine ⟨_,?_,j.ds hx⟩
    linarith only [j.ap (Ioo_subset_Icc_self hx),j.bp (Ioo_subset_Icc_self hx)]
  have hi := right_mem_Icc.mpr j.low.le
  apply le_trans _ (hm ht hi ht.2)
  rw [S,sub_nonneg]
  apply Real.log_le_log (j.dp hi)
  rw [D,E,gap,gap,(j.f.curve _ j.hi).up.end_half,(j.f.curve _ j.hi).down.end_half,
    sub_zero,sub_zero]
  exact (j.f.curve _ j.hj).le ⟨j.low.le,j.lt.le⟩

theorem bound (ht : t ∈ Icc T j.i) : j.S t ≤ 8/j.f.c*√(j.j-t) := by
  have h₁ := (sandwich j.f.toStrip (j.f.curve _ j.hi).down (j.f.curve _ j.hj).down
    j.lt.le j.high ht).1
  have h₂ := (sandwich j.f.toStrip (j.f.curve _ j.hi).up (j.f.curve _ j.hj).up
    j.lt.le j.high ht).2
  have hw := weight_pos j.f.c j.j t
  have h₃ : j.E t ≤ weight j.f.c j.j t * j.D t * weight j.f.c j.j t :=
    (div_le_iff₀ hw).mp (h₁.trans h₂)
  have h := Real.log_le_log (j.ep ht) h₃
  rw [log_mul (mul_pos hw (j.dp ht)).ne' hw.ne',log_mul hw.ne' (j.dp ht).ne',
    weight,log_exp] at h
  unfold S
  rw [show 8/j.f.c*√(j.j-t) = 4/j.f.c*√(j.j-t) + 4/j.f.c*√(j.j-t) by ring]
  linarith only [h]

end Jump

end Turns
end PositiveCycles
