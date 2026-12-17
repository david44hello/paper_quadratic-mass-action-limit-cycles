/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Family
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Logarithmic derivatives of secants between turns -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

structure Jump (k : ℝ → ℝ) (T M : ℝ) where
  f : Family k T M
  i : ℝ
  j : ℝ
  low : T < i
  lt : i < j
  high : j ≤ M

def slope (U u : ℝ → ℝ) (t : ℝ) := 2/(U t+u t)

theorem slope_deriv {n : ℝ} (d : Strip k T M) (h : Wing s k T m u) (H : Wing s k T n U)
    (hm : m < n) (hn : n ≤ M) (ht : t ∈ Ioo T m) :
    HasDerivAt (fun x => log (gap U u x)) (s*slope U u t) t := by
  have hp := gap_pos d h H hm hn (Ioo_subset_Icc_self ht)
  have hh := add_pos (H.pos t ⟨ht.1.le,ht.2.trans hm⟩) (h.pos _ (Ioo_subset_Ico_self ht))
  convert (gap_deriv h H hm.le ht).log hp.ne' using 1
  rw [slope,eq_div_iff hp.ne']
  unfold gap half
  field_simp
  ring

namespace Jump
variable (j : Jump k T M)

theorem hi : j.i ∈ Ioc T M := ⟨j.low,j.lt.le.trans j.high⟩
theorem hj : j.j ∈ Ioc T M := ⟨j.low.trans j.lt,j.high⟩

def D := gap (j.f.up j.j) (j.f.up j.i)
def E := gap (j.f.down j.j) (j.f.down j.i)
def A := slope (j.f.up j.j) (j.f.up j.i)
def B := slope (j.f.down j.j) (j.f.down j.i)
def S (t : ℝ) := log (j.E t) - log (j.D t)

theorem dp (ht : t ∈ Icc T j.i) : 0 < j.D t :=
  gap_pos j.f.toStrip (j.f.curve _ j.hi).up (j.f.curve _ j.hj).up j.lt j.high ht

theorem ep (ht : t ∈ Icc T j.i) : 0 < j.E t :=
  gap_pos j.f.toStrip (j.f.curve _ j.hi).down (j.f.curve _ j.hj).down j.lt j.high ht

theorem ap (ht : t ∈ Icc T j.i) : 0 < j.A t :=
  div_pos (by norm_num) (add_pos_of_pos_of_nonneg
    ((j.f.curve _ j.hj).pu t ⟨ht.1,ht.2.trans_lt j.lt⟩) ((j.f.curve _ j.hi).up.nonneg ht))

theorem bp (ht : t ∈ Icc T j.i) : 0 < j.B t :=
  div_pos (by norm_num) (add_pos_of_pos_of_nonneg
    ((j.f.curve _ j.hj).pv t ⟨ht.1,ht.2.trans_lt j.lt⟩) ((j.f.curve _ j.hi).down.nonneg ht))

theorem cd : ContinuousOn (fun x => log (j.D x)) (Icc T j.i) :=
  (gap_cont (j.f.curve _ j.hi).up (j.f.curve _ j.hj).up j.lt.le).log
    (fun _ ht => (j.dp ht).ne')

theorem ce : ContinuousOn (fun x => log (j.E x)) (Icc T j.i) :=
  (gap_cont (j.f.curve _ j.hi).down (j.f.curve _ j.hj).down j.lt.le).log
    (fun _ ht => (j.ep ht).ne')

theorem cs : ContinuousOn j.S (Icc T j.i) := j.ce.sub j.cd

theorem dd (ht : t ∈ Ioo T j.i) : HasDerivAt (fun x => log (j.D x)) (j.A t) t := by
  simpa only [D,A,one_mul] using slope_deriv j.f.toStrip (j.f.curve _ j.hi).up
    (j.f.curve _ j.hj).up j.lt j.high ht

theorem de (ht : t ∈ Ioo T j.i) : HasDerivAt (fun x => log (j.E x)) (-j.B t) t := by
  simpa only [E,B,neg_one_mul] using slope_deriv j.f.toStrip (j.f.curve _ j.hi).down
    (j.f.curve _ j.hj).down j.lt j.high ht

theorem ds (ht : t ∈ Ioo T j.i) : HasDerivAt j.S (-j.B t-j.A t) t :=
  (j.de ht).sub (j.dd ht)

end Jump

end Turns
end PositiveCycles
