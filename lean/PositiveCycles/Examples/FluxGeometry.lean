/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.IntegralFamily
public import PositiveCycles.Examples.NormalLine
public import PositiveCycles.Examples.Radial
public import PositiveCycles.Examples.Spin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Radial segments in the annulus -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Flux

open Set Isolation

def diff (z : Pair) := z.2-z.1
def mix (z : Pair) (s : ℝ) := z.1+s • diff z
def align (z : Pair) := cross (z.1-p) (z.2-p)
def dot (z : Pair) := inner₂ (z.1-p) (z.2-p)

variable {x y : Point} {k : ℝ}

theorem off_center (hx : x ∈ K) : x-p ≠ 0 :=
  sub_ne_zero.mpr fun h => no_zero x hx (h.symm ▸ fixed_points.1)

theorem angular_cross (hx : x ∈ K) : 0 < cross (baseField.eval x) (x-p) := by
  convert angular_pos hx using 1
  simp only [cross,p,angular,toLocal,Prod.fst_sub,Prod.snd_sub]
  ring

theorem radial_pair_of_sign (hx : x-p ≠ 0) (hy : y-p ≠ 0)
    (ha : align (x,y) = 0) (hd : 0 ≤ dot (x,y)) :
    ∃ k > (0:ℝ), y-p = k • (x-p) := by
  have hl : (ChordZero.line p (x-p)).eval y = 0 := by
    simp only [align,cross,ChordZero.line,Line.eval,Line.linear,Prod.fst_sub,Prod.snd_sub] at ha ⊢
    linear_combination -ha
  obtain ⟨k,he⟩ := ChordZero.along_line hx hl
  have hh : y-p = k • (x-p) := by rw [he,add_sub_cancel_left]
  have hd' : dot (x,y) = k * square (x-p) := by
    change inner₂ (x-p) (y-p) = _
    rw [hh]
    simp only [square,inner₂,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hk : k ≠ 0 := fun hk => hy (by rw [hh,hk,zero_smul])
  exact ⟨k,lt_of_le_of_ne (nonneg_of_mul_nonneg_left (hd.trans_eq hd')
    (square_pos hx)) hk.symm,hh⟩

theorem radial_pair (hx : x ∈ K) (hy : y ∈ K) (ha : align (x,y) = 0) (hd : 0 ≤ dot (x,y)) :
    ∃ k > (0:ℝ), y-p = k • (x-p) :=
  radial_pair_of_sign (off_center hx) (off_center hy) ha hd

theorem toLocal_scale (he : y-p = k • (x-p)) : toLocal y = k • toLocal x := by
  have hh := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  apply Prod.ext <;> simp only [toLocal,p,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] at hh hv ⊢
  · linarith
  · linarith

theorem section_convex {z : Point} (hz : z ≠ 0) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : AnnulusUV (a*z.1) (a*z.2)) (hb' : AnnulusUV (b*z.1) (b*z.2))
    (ht : t ∈ Icc (0:ℝ) 1) :
    AnnulusUV ((a+t*(b-a))*z.1) ((a+t*(b-a))*z.2) := by
  obtain ⟨M,-,-,hM,hm⟩ := Oval.radial_interval hz
  let r := a+t*(b-a)
  have h₁ : a ∈ Icc 0 M := ⟨ha,(hM _ ha).mp ha'.2.2⟩
  have h₂ : b ∈ Icc 0 M := ⟨hb,(hM _ hb).mp hb'.2.2⟩
  have h₃ : r ∈ Icc 0 M := by
    unfold r
    constructor
    · nlinarith [ht.1,ht.2]
    · nlinarith [ht.1,ht.2,h₁.2,h₂.2]
  refine ⟨?_,?_,(hM r h₃.1).mpr h₃.2⟩
  · rcases le_total a b with h|h
    · exact ha'.1.trans (hm.monotoneOn h₁ h₃ (by nlinarith [ht.1]))
    · exact hb'.1.trans (hm.monotoneOn h₂ h₃ (by nlinarith [ht.2]))
  · rcases le_total a b with h|h
    · exact (hm.monotoneOn h₃ h₂ (by unfold r; nlinarith [ht.2])).trans hb'.2.1
    · exact (hm.monotoneOn h₃ h₁ (by unfold r; nlinarith [ht.1])).trans ha'.2.1

theorem radial_segment (hx : x ∈ K) (hy : y ∈ K) (hk : 0 < k) (he : y-p = k • (x-p))
    (s : ℝ) (hs : s ∈ Icc 0 1) : mix (x,y) s ∈ K := by
  have hz : toLocal x ≠ 0 := by
    intro h
    have hp := AnnulusUV.pos (show AnnulusUV (toLocal x).1 (toLocal x).2 from hx)
    simp [h,rSq] at hp
  have hr : mix (x,y) s-p = (1+s*(k-1)) • (x-p) := by
    have he' : y = k • (x-p) + p := sub_eq_iff_eq_add.mp he
    rw [he']
    apply Prod.ext <;> simp only [mix,diff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have hh : AnnulusUV (toLocal y).1 (toLocal y).2 := hy
  rw [toLocal_scale he] at hh
  change Annulus (mix (x,y) s)
  rw [Annulus,toLocal_scale hr]
  exact section_convex hz zero_le_one hk.le (by simpa using (show AnnulusUV
    (toLocal x).1 (toLocal x).2 from hx)) hh hs

end Flux

end PositiveCycles.Examples
