/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A singular flux lies strictly between two distinct positive equilibria -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

namespace Table

variable {d : Table} {q r : Flux} {t : ℝ} {p : Params}

theorem blend_good (hq : d.Good q) (hr : d.Good r) (ht : t ∈ Icc (0:ℝ) 1) :
    d.Good (blend q r t) := by
  refine ⟨bright_blend hq.1 hr.1 ht,?_⟩
  rw [blend,map_add,map_smul,map_smul,hq.2,hr.2,smul_zero,smul_zero,add_zero]

theorem projective (h : d.HasRegular) (hq : Bright q)
    (he : d.affine p = logs r - logs q) (hk : ∃ k : ℝ, 0 < k ∧ r = k • q) : p.2 = 0 := by
  obtain ⟨k,hk,rfl⟩ := hk
  have hu : p = (Real.log k,0) := by
    apply d.affine_injective h
    rw [he]
    funext i
    simp [logs,Real.log_mul hk.ne' (hq i).ne',affine]
  rw [hu]

theorem critical (h : d.HasRegular) (hq : d.Good q) (hr : d.Good r)
    (he : d.affine p = logs r - logs q) (hn : p.2 ≠ 0) :
    ∃ t ∈ Ioo (0:ℝ) 1, d.Q (blend q r t) = 0 := by
  obtain ⟨t,ht,u,hu⟩ := log_rolle (d.affine_injective h) hq.1 hr.1 he
  refine ⟨t,ht,?_⟩
  have hv := blend_good hq hr (Ioo_subset_Icc_self ht)
  have hd : blend q r t * d.affine u = r-q := by
    rw [hu]
    funext i
    exact mul_div_cancel₀ _ (hv.1 i).ne'
  by_contra hne
  have hs := d.constant hv hne (p := u) (by rw [hd,map_sub,hr.2,hq.2,sub_self])
  have hb : r-q = u.1 • blend q r t := by
    rw [← hd,d.expand,hs]
    simp
  exact hn (projective h hq.1 he (proportional hq.1 hr.1 ht hb))

end Table

end Census
end PositiveCycles
