/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Enclosure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Four strict signs, each uniform on a neighborhood of one test radius -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

def Falling (s : ℝ) := ∀ z, ρ z ∈ Icc (s^2/2) (2*s^2) → rate z < 0
def Rising (s : ℝ) := ∀ z, ρ z ∈ Icc (s^2/2) (2*s^2) → 0 < rate z

theorem falling {s : ℝ} (hs : 0 < s) (hh : 2*s^2 ≤ (1/10^5)^2)
    (ht : upper (s^2/2) (2*s^2) < 0) : Falling s := by
  intro z hz
  exact (enclose (by positivity) hh hz).2.trans_lt
    (mul_neg_of_neg_of_pos ht (lt_of_lt_of_le (by positivity) hz.1))

theorem rising {s : ℝ} (hs : 0 < s) (hh : 2*s^2 ≤ (1/10^5)^2)
    (ht : 0 < lower (s^2/2) (2*s^2)) : Rising s := by
  intro z hz
  exact (mul_pos ht (lt_of_lt_of_le (by positivity) hz.1)).trans_le
    (enclose (by positivity) hh hz).1

theorem sign_one : Falling (1/10^80) := by apply falling <;> norm_num [upper,ε]
theorem sign_two : Rising (1/10^60) := by apply rising <;> norm_num [lower,ε]
theorem sign_three : Falling (1/10^15) := by apply falling <;> norm_num [upper,ε]
theorem sign_four : Rising (1/10^6) := by apply rising <;> norm_num [lower,ε]

theorem axis_deriv (x : ℝ) :
    HasDerivAt (fun s => energy s 0) (2*x + tailX x 0) x := by
  convert energy_motion (hasDerivAt_id' x) (hasDerivAt_const x (0:ℝ)) using 1
  rw [change,quadratic,tailX]
  unfold Piece.dir
  ring

theorem axis_increasing : StrictMonoOn (fun s => energy s 0) (Ioo 0 (1/10^5)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x _ => (axis_deriv x).continuousAt.continuousWithinAt)
  intro x hx
  rw [isOpen_Ioo.interior_eq] at hx
  rw [(axis_deriv x).deriv]
  have ht := tail_bound (abs_of_pos hx.1).le (by simpa using hx.1.le : |(0:ℝ)| ≤ x) hx.2.le
  linarith only [hx.1,mul_lt_mul_of_pos_left hx.2 hx.1,(abs_le.mp ht).1]

end Charts.Small
end PositiveCycles
