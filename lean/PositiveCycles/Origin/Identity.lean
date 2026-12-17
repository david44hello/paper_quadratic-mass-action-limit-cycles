/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Motion
public import PositiveCycles.Origin.Errors
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # How the two radial reserves dominate the signed errors -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

def gapRows (X Y : ℝ) :=
  same F0 X Y +
  (nextDegree F0 X Y + same F1 X Y) +
  (nextDegree F1 X Y + same F2 X Y) +
  (nextDegree F2 X Y + same F3 X Y) +
  (nextDegree F3 X Y + same F4 X Y) +
  (nextDegree F4 X Y + same F5 X Y) +
  (nextDegree F5 X Y + same F6 X Y) +
  (nextDegree F6 X Y + same F7 X Y) +
  (nextDegree F7 X Y + same F8 X Y) +
  (nextDegree F8 X Y + same F9 X Y) +
  nextDegree F9 X Y

set_option maxHeartbeats 4000000 in
theorem gap_rows (X Y : ℝ) : gap X Y = gapRows X Y := by
  unfold gap testPoly travel gapRows same nextDegree Piece.dir
  ring

theorem gap_identity (X Y : ℝ) :
    gap X Y = high X Y 1/10^18 + lowError X Y + highError X Y +
      R X Y^3/10^6 + R X Y^5/10^14 - 304*R X Y^2/10^18 := by
  rw [gap_rows,gapRows,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  unfold high lowError highError
  ring

theorem gap_pos {X Y : ℝ} (hr : (1/40000)^2 ≤ R X Y) (hb : 0 ≤ high X Y 1) :
    0 < gap X Y := by
  let r := Real.sqrt (R X Y)
  have hp : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = R X Y := Real.sq_sqrt (le_trans (sq_nonneg _) hr)
  have hm := (sq_le_sq₀ (show (0:ℝ) ≤ 1/40000 by norm_num) hp).mp (hr.trans_eq he.symm)
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hm
  obtain ⟨hx,hy⟩ := Small.coordinates (z := (X,Y)) hp he.ge
  have hl := (abs_le.mp (low_bound hx hy hm)).1
  have hu := (abs_le.mp (high_bound hx hy)).1
  have h4 := low_power hm (show 4 ≤ 6 by decide)
  norm_num at h4
  rw [gap_identity,← he,← pow_mul,← pow_mul,← pow_mul]
  norm_num
  linarith only [hb,hl,hu,h4,pow_pos hr' 6,pow_pos hr' 10]

end Charts.Origin
end PositiveCycles
