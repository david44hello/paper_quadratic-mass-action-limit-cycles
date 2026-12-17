/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Solving the modified equation over the whole square-root interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

open Metric
open scoped NNReal

variable {r x : ℝ}

theorem old_time (h : T < m) (hm : m ≤ M) (hr : r ∈ Icc 0 (√(m-T))) :
    m-r^2 ∈ Icc T M := by
  have hh := pow_le_pow_left₀ hr.1 hr.2 2
  rw [sq_sqrt (sub_nonneg.mpr h.le)] at hh
  exact ⟨by linarith,by linarith [sq_nonneg r]⟩

theorem solve (d : Strip k T M) (hs : s = 1 ∨ s = -1) (h : T < m) (hm : m ≤ M) :
    ∃ E : ℝ → ℝ, E 0 = 0 ∧ ContinuousOn E (Icc 0 (√(m-T))) ∧
      ∀ r ∈ Ioo 0 (√(m-T)), HasDerivAt E (rhs s d.c m k r (E r)) r := by
  let S := √(m-T)
  have hs' : 0 < S := sqrt_pos.mpr (sub_pos.mpr h)
  have hc := d.small
  have hK := d.large
  let A := 1+d.K+8*S^2+d.c*S
  have hA : 0 < A := by unfold A; positivity
  have hcA : d.c*S ≤ A := by unfold A; linarith [sq_nonneg S]
  have hKA : d.K ≤ A := by unfold A; linarith [sq_nonneg S,mul_pos hc hs']
  have hSA : 8*S^2 ≤ A := by unfold A; linarith [mul_pos hc hs']
  let a : ℝ≥0 := ⟨A^2/2,by positivity⟩
  let L : ℝ≥0 := ⟨2*S*(d.K+A),by positivity⟩
  let K : ℝ≥0 := ⟨2/d.c,by positivity⟩
  let zero : Icc (0:ℝ) S := ⟨0,left_mem_Icc.mpr hs'.le⟩
  have hf : IsPicardLindelof (rhs s d.c m k) zero 0 a 0 L K := by
    constructor
    · intro t ht
      exact (lipschitz hs hc ht.1 m k).lipschitzOnWith
    · intro x _
      have hk : ContinuousOn (fun t => k (m-t^2)) (Icc 0 S) :=
        d.pos.1.comp (by fun_prop : ContinuousOn (fun t : ℝ => m-t^2) (Icc 0 S))
          (fun _ ht => old_time h hm ht)
      have hsp : Continuous (fun t : ℝ => speed d.c t x) := by unfold speed; fun_prop
      exact (continuousOn_const.mul continuousOn_id).mul
        (hk.sub (continuousOn_const.mul hsp.continuousOn))
    · intro t ht x hx
      have ht' : t ∈ Icc (0:ℝ) S := ht
      have hx' : |x| ≤ A^2/2 := by
        rw [mem_closedBall, Real.dist_eq,sub_zero] at hx
        exact hx
      have hu : speed d.c t x ≤ A := by
        apply (sq_le_sq₀ (show 0 ≤ speed d.c t x from sqrt_nonneg _) hA.le).mp
        rw [speed_sq]
        exact max_le (by linarith [(abs_le.mp hx').2]) (pow_le_pow_left₀
          (mul_nonneg hc.le ht'.1) ((mul_le_mul_of_nonneg_left ht'.2 hc.le).trans hcA) 2)
      have hp := d.pos.2 _ (old_time h hm ht)
      have hb := d.high _ (old_time h hm ht)
      have h₀ : 0 ≤ speed d.c t x := sqrt_nonneg _
      change ‖rhs s d.c m k t x‖ ≤ 2*S*(d.K+A)
      rw [Real.norm_eq_abs,rhs,abs_mul,abs_of_nonneg (show 0 ≤ 2*t by linarith [ht'.1])]
      refine mul_le_mul (by linarith [ht'.2]) ?_ (abs_nonneg _) (by positivity)
      rw [abs_le]
      rcases hs with e|e <;> rw [e] <;> constructor <;> linarith
    · change 2*S*(d.K+A)*max (S-0) (0-0) ≤ A^2/2-(0:ℝ)
      rw [sub_zero,sub_zero,sub_zero,max_eq_left hs'.le]
      linarith only [mul_le_mul_of_nonneg_right hSA hA.le,
        mul_le_mul_of_nonneg_right hKA (sq_nonneg S)]
  obtain ⟨E,hE,hd⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨E,hE,fun t ht => (hd _ ht).continuousWithinAt,fun t ht => ?_⟩
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Turns
end PositiveCycles
