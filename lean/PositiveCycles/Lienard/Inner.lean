/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Level
import Mathlib.Tactic.Linarith

/-! # The sign of the weighted displacement for one arc -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

namespace Arc
variable {L : Side} (f : Arc L)

theorem inner : L.σ * (W f.c (f.z f.b) - W f.c (f.z f.a)) < 0 := by
  obtain ⟨k,hk,hc,h⟩ := f.cut_level
  obtain ⟨y⟩ := f.cut hk.1 h
  have hl : Icc f.a y.i ⊆ Icc f.a f.b := Icc_subset_Icc_right y.imem.2.le
  have hr : Icc y.j f.b ⊆ Icc f.a f.b := Icc_subset_Icc_left y.jmem.1.le
  have hx : ∀ t ∈ Ioo f.a y.i, f.x t < k := fun _ ht => y.before ⟨ht.1.le,ht.2⟩
  have hy : ∀ t ∈ Ioo y.j f.b, f.x t < k := fun _ ht => y.after ⟨ht.1,ht.2.le⟩
  have hi := y.side_rise hc hl hx (left_mem_Icc.mpr y.early.1.le)
    (right_mem_Icc.mpr y.early.1.le) y.early.1
  have hj := y.side_rise hc hr hy (left_mem_Icc.mpr y.late.2.le)
    (right_mem_Icc.mpr y.late.2.le) y.late.2
  rw [K_start] at hi
  rw [K_finish] at hj
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' y.span.le (f.cK.mono y.middle_sub)
    (mem_Icc.mpr ⟨hj.le,hi.le⟩)
  have h₁ := y.side_pair hc y.early.1 hl hx hw (he.trans f.K_start.symm)
    (left_mem_Icc.mpr y.span.le) rfl
  have h₂ := y.side_pair hc y.late.2 hr hy (right_mem_Icc.mpr y.span.le)
    rfl hw (he.trans f.K_finish.symm)
  rw [P_self] at h₁ h₂
  have hh := h₂.trans h₁
  simp only [P,chord,H_start,H_finish,exp_zero,mul_one,f.start,f.finish,L.atA,sub_self,
    zero_mul] at hh
  linarith only [hh]

end Arc

end Lienard
end PositiveCycles
