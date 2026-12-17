/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Certificates
public import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The algebraic parameter for eight reactions -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

variable {k : ℝ}

theorem H_ends : H 2 < -1 ∧ 5 < H 3 := by norm_num [H,A,B,μ]

theorem root_exists : ∃ k : ℝ, 2 < k ∧ k < 3 ∧ H k = 0 := by
  have hc : ContinuousOn H (Set.Icc 2 3) := by
    have hB : ContinuousOn B (Set.Icc 2 3) := by
      unfold B
      exact (continuousOn_id.add continuousOn_const).sub
        (continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (by linarith [hx.1] : 0 < x)))
    have hA : ContinuousOn A (Set.Icc 2 3) :=
      ((continuousOn_const.sub continuousOn_id).sub hB).div_const _
    exact ((continuousOn_const.mul hA).sub continuousOn_const).add (continuousOn_id.mul hB)
  obtain ⟨k,hk,h⟩ := intermediate_value_Icc (by norm_num : (2:ℝ) ≤ 3) hc
    (show (0:ℝ) ∈ Set.Icc (H 2) (H 3) from ⟨by linarith [H_ends.1],by linarith [H_ends.2]⟩)
  refine ⟨k,lt_of_le_of_ne hk.1 ?_,lt_of_le_of_ne hk.2 ?_,h⟩ <;>
    intro he <;> subst k <;> linarith [H_ends.1,H_ends.2]

def cubicValue (k : ℝ) : ℝ :=
  (6+μ)*k^3+(20+2*μ)*k^2-(96+24*μ)*k+(48+20*μ+2*μ^2)

theorem cubic_identity (hk : k ≠ 0) : 2*cubicValue k = k*(12+2*μ)*H k := by
  have hd : 0 < 12+2*μ := by norm_num [μ]
  unfold H A B cubicValue
  field_simp
  ring

open Polynomial in
def rootPoly : Polynomial ℚ :=
  let m : ℚ := 1/10^12
  Polynomial.C (6+m)*X^3 + Polynomial.C (20+2*m)*X^2 -
    Polynomial.C (96+24*m)*X + Polynomial.C (48+20*m+2*m^2)

theorem root_algebraic (hk : 2 < k) (h : H k = 0) : IsAlgebraic ℚ k := by
  have hp : ∀ t : ℝ, Polynomial.aeval t rootPoly = cubicValue t := by
    intro t
    norm_num [rootPoly,cubicValue,μ,Polynomial.aeval_C,Polynomial.aeval_X]
  refine ⟨rootPoly,?_,?_⟩
  · intro hz
    have hh := hp 0
    rw [hz,map_zero] at hh
    norm_num [cubicValue,μ] at hh
  · rw [hp]
    have hi := cubic_identity (show k ≠ 0 by linarith)
    rw [h] at hi
    linarith

theorem B_mono : StrictMonoOn B (Set.Icc 2 3) := by
  intro x hx y _ hxy
  have hx' : 0 < x := by linarith [hx.1]
  have hm : 0 < 6+μ := by norm_num [μ]
  unfold B
  exact sub_lt_sub (add_lt_add_left hxy _) (div_lt_div_of_pos_left hm hx' hxy)

theorem B_ends : B 2 = 5-μ/2 ∧ B 3 = 7-μ/3 := by unfold B; constructor <;> ring

theorem parameter_bounds (hk : 2 ≤ k) (hk' : k ≤ 3) :
    0 < B k ∧ 16/100 < A k ∧ A k < 42/100 ∧ 0 < C k ∧ 4-4*μ ≤ U k ∧ 0 < U k := by
  have hl : B 2 ≤ B k := B_mono.monotoneOn ⟨le_rfl,by norm_num⟩ ⟨hk,hk'⟩ hk
  have hh : B k ≤ B 3 := B_mono.monotoneOn ⟨hk,hk'⟩ ⟨by norm_num,le_rfl⟩ hk'
  rw [B_ends.1] at hl
  rw [B_ends.2] at hh
  have hb : 0 < B k := by unfold μ at *; linarith
  have hd : 0 < 12+2*μ := by norm_num [μ]
  have ha : 16/100 < A k := by rw [A,lt_div_iff₀ hd]; unfold μ at *; linarith
  have ha' : A k < 42/100 := by rw [A,div_lt_iff₀ hd]; unfold μ at *; linarith
  have hC : 0 < C k := by
    apply mul_pos (by linarith : 0 < 1-A k)
    unfold μ
    linarith
  have hu : 4-4*μ ≤ U k := by
    have hsq : 4 ≤ k^2 := by nlinarith
    have ht := mul_le_mul (by linarith : 8 ≤ 6+k) hsq (by norm_num) (by linarith)
    unfold U μ
    linarith
  exact ⟨hb,ha,ha',hC,hu,lt_of_lt_of_le (by norm_num [μ]) hu⟩

end PositiveCycles.Examples
