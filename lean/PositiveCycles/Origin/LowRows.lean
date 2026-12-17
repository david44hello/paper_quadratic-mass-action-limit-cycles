/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Polynomial
public import PositiveCycles.Examples.Majorants
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact coefficients and remainders in degrees 0 through 5 -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

variable {X Y r : ℝ}

theorem boundTerm {a d : ℝ} {i j : ℕ} (hx : |X| ≤ r) (hy : |Y| ≤ r)
    (ha : |a| ≤ d) : |a*X^i*Y^j| ≤ d*r^(i+j) := by
  rw [pow_add,← mul_assoc]
  exact Examples.Bounds.mul (Examples.Bounds.mul ha (Examples.Bounds.pow hx i))
    (Examples.Bounds.pow hy j)

def Z0 (X Y : ℝ) :=
  (-1 / 10^200)*X^0*Y^0

theorem boundZ0 (hx : |X| ≤ r) (hy : |Y| ≤ r) :
    |Z0 X Y| ≤ 1*(1/10^43)*r^0 := by
  let b := (1/10^43)*r^0
  rw [show 1*(1/10^43)*r^0 = b by dsimp [b]; ring]
  unfold Z0
  all_goals
    apply boundTerm hx hy
    norm_num [abs_of_pos,abs_of_neg]

set_option maxHeartbeats 6000000 in
theorem row0 (X Y : ℝ) :
    same F0 X Y = Z0 X Y := by
  simp only [same,F0,Piece.dir,Piece.term,song,Z0]
  ring

def Z1 (X Y : ℝ) :=
  (449999999999991 / (125*10^212))*X^0*Y^1 +
  (-799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000001 / (25*10^213))*X^1*Y^0

theorem boundZ1 (hx : |X| ≤ r) (hy : |Y| ≤ r) :
    |Z1 X Y| ≤ 2*(1/10^43)*r^1 := by
  let b := (1/10^43)*r^1
  rw [show 2*(1/10^43)*r^1 = b + b by dsimp [b]; ring]
  unfold Z1
  repeat' apply Examples.Bounds.add
  all_goals
    apply boundTerm hx hy
    norm_num [abs_of_pos,abs_of_neg]

set_option maxHeartbeats 6000000 in
theorem row1 (X Y : ℝ) :
    nextDegree F0 X Y + same F1 X Y = Z1 X Y := by
  simp only [nextDegree,tilt,P,Q,F0,same,F1,Piece.dir,Piece.plus,Piece.term,song,Z1]
  ring

def Z2 (X Y : ℝ) :=
  (-507337016644979 / 10^214)*X^0*Y^2 +
  (179999999999996399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999977750000000000894999999999991 / (3125*10^225))*X^1*Y^1 +
  (49999999999999 / (390625*10^61))*X^2*Y^0

theorem boundZ2 (hx : |X| ≤ r) (hy : |Y| ≤ r) :
    |Z2 X Y| ≤ 3*(1/10^43)*r^2 := by
  let b := (1/10^43)*r^2
  rw [show 3*(1/10^43)*r^2 = b + b + b by dsimp [b]; ring]
  unfold Z2
  repeat' apply Examples.Bounds.add
  all_goals
    apply boundTerm hx hy
    norm_num [abs_of_pos,abs_of_neg]

set_option maxHeartbeats 6000000 in
theorem row2 (X Y : ℝ) :
    nextDegree F1 X Y + same F2 X Y = Z2 X Y := by
  simp only [nextDegree,tilt,P,Q,F1,same,F2,Piece.dir,Piece.plus,Piece.term,song,Z2]
  ring

def Z3 (X Y : ℝ) :=
  (346935160391843732943201040003072000000006221 / 10^244)*X^0*Y^3 +
  (937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003081856354031058912872919377589 / (3125*10^227))*X^1*Y^2 +
  (-6835937522249999999999105000000000009 / (9765625*10^74))*X^2*Y^1 +
  (-11094276261118638079999999967232000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000541475359791932651303115733312853333333361 / (8*10^242))*X^3*Y^0

theorem boundZ3 (hx : |X| ≤ r) (hy : |Y| ≤ r) :
    |Z3 X Y| ≤ 4*(1/10^43)*r^3 := by
  let b := (1/10^43)*r^3
  rw [show 4*(1/10^43)*r^3 = b + b + b + b by dsimp [b]; ring]
  unfold Z3
  repeat' apply Examples.Bounds.add
  all_goals
    apply boundTerm hx hy
    norm_num [abs_of_pos,abs_of_neg]

set_option maxHeartbeats 6000000 in
theorem row3 (X Y : ℝ) :
    nextDegree F2 X Y + same F3 X Y = Z3 X Y := by
  simp only [nextDegree,tilt,P,Q,F2,same,F3,Piece.dir,Piece.plus,Piece.term,song,Z3]
  ring

def Z4 (X Y : ℝ) :=
  (175999999999997708800000002488399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999884414275799569 / 10^214)*X^0*Y^4 +
  (-37200000543898456626949972709121664004915200000009953600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065442255945207573039521303824128707195841209 / 10^244)*X^1*Y^3 +
  (87999999999998819 / (25*10^44))*X^2*Y^2 +
  (5306666703973926913914161476736499208622080000002949120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003757010745175431540713138091755661439168211 / (2*10^243))*X^3*Y^1 +
  (21999999999999721900000005103503597919326513031157333128533333333610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001134642029605071240825435672243279556132677 / (125*10^241))*X^4*Y^0

theorem boundZ4 (hx : |X| ≤ r) (hy : |Y| ≤ r) :
    |Z4 X Y| ≤ 5*(1/10^26)*r^4 := by
  let b := (1/10^26)*r^4
  rw [show 5*(1/10^26)*r^4 = b + b + b + b + b by dsimp [b]; ring]
  unfold Z4
  repeat' apply Examples.Bounds.add
  all_goals
    apply boundTerm hx hy
    norm_num [abs_of_pos,abs_of_neg]

set_option maxHeartbeats 6000000 in
theorem row4 (X Y : ℝ) :
    nextDegree F3 X Y + same F4 X Y = Z4 X Y - 304*R X Y^2/10^18 := by
  simp only [nextDegree,tilt,P,Q,F3,same,F4,Piece.dir,Piece.plus,Piece.term,song,Z4,R]
  ring

def Z5 (X Y : ℝ) :=
  (2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003335428351808015727312807082422421904452449 / (2*10^243))*X^0*Y^5 +
  (-66965755933218565117241599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999959001090795445130528955307753930296575667297 / (2*10^244))*X^1*Y^4 +
  (-1045595255917869054792426960478696175871292804158791 / (3125*10^93))*X^2*Y^3 +
  (-94677121663578000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019136100945642043162847737799876948593019523 / 10^244)*X^3*Y^2 +
  (19680096918450445615438619069717958106381883394661724799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996068584645649868216863365305687995595431419 / (2*10^243))*X^4*Y^1 +
  (72902433184101528084220352469737693581144086726006937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994613954050846966936853760155489682382067899 / (2*10^244))*X^5*Y^0

theorem boundZ5 (hx : |X| ≤ r) (hy : |Y| ≤ r) :
    |Z5 X Y| ≤ 6*(1/10^43)*r^5 := by
  let b := (1/10^43)*r^5
  rw [show 6*(1/10^43)*r^5 = b + b + b + b + b + b by dsimp [b]; ring]
  unfold Z5
  repeat' apply Examples.Bounds.add
  all_goals
    apply boundTerm hx hy
    norm_num [abs_of_pos,abs_of_neg]

set_option maxHeartbeats 6000000 in
theorem row5 (X Y : ℝ) :
    nextDegree F4 X Y + same F5 X Y = Z5 X Y := by
  simp only [nextDegree,tilt,P,Q,F4,same,F5,Piece.dir,Piece.plus,Piece.term,song,Z5]
  ring

end Charts.Origin
end PositiveCycles
