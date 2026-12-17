/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Positive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A homogeneous subdivision certificate for the two tilted half-planes -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

abbrev Vec := ℝ × ℝ × ℝ

def Cone (P : ℝ → ℝ → ℝ → ℝ) (A B C : Vec) :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    let p := a • A + b • B + c • C
    0 ≤ P p.1 p.2.1 p.2.2

variable {P : ℝ → ℝ → ℝ → ℝ} {A B C : Vec}

theorem ab (hl : Cone P (A+B) B C) (hr : Cone P A (A+B) C) : Cone P A B C := by
  intro a b c ha hb hc
  rcases le_total a b with h|h
  · have he : a • A + b • B + c • C = a • (A+B) + (b-a) • B + c • C := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    exact hl _ _ _ ha (sub_nonneg.mpr h) hc
  have he : a • A + b • B + c • C = (a-b) • A + b • (A+B) + c • C := by
    rw [smul_add,sub_smul]; abel
  rw [he]
  exact hr _ _ _ (sub_nonneg.mpr h) hb hc

theorem ac (hl : Cone P (A+C) B C) (hr : Cone P A B (A+C)) : Cone P A B C := by
  intro a b c ha hb hc
  rcases le_total a c with h|h
  · have he : a • A + b • B + c • C = a • (A+C) + b • B + (c-a) • C := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    exact hl _ _ _ ha hb (sub_nonneg.mpr h)
  have he : a • A + b • B + c • C = (a-c) • A + b • B + c • (A+C) := by
    rw [smul_add,sub_smul]; abel
  rw [he]
  exact hr _ _ _ (sub_nonneg.mpr h) hb hc

theorem bc (hl : Cone P A (B+C) C) (hr : Cone P A B (B+C)) : Cone P A B C := by
  intro a b c ha hb hc
  rcases le_total b c with h|h
  · have he : a • A + b • B + c • C = a • A + b • (B+C) + (c-b) • C := by
      rw [smul_add,sub_smul]; abel
    rw [he]
    exact hl _ _ _ ha hb (sub_nonneg.mpr h)
  have he : a • A + b • B + c • C = a • A + (b-c) • B + c • (B+C) := by
    rw [smul_add,sub_smul]; abel
  rw [he]
  exact hr _ _ _ ha (sub_nonneg.mpr h) hc

def east : Vec := (1,0,0)
def west : Vec := (-1,-13/200,0)
def upE : Vec := (0,1,20/19)
def upW : Vec := (0,1,100/99)
def down : Vec := (0,-1,0)
def axis : Vec := (0,0,1/2)

theorem cone_eval {a b c x y : ℝ} (h : Cone P A B C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : a • A + b • B + c • C = (x,y,1)) : 0 ≤ P x y 1 := by
  have hf := h _ _ _ ha hb hc
  rw [he] at hf
  exact hf

theorem cover (h₁ : Cone P east upE axis) (h₂ : Cone P west upW axis)
    (h₃ : Cone P east down axis) (h₄ : Cone P west down axis)
    {x y : ℝ} (hu : y < 19/20) (hv : y < 99/100 + 13/200*x) :
    0 ≤ P x y 1 := by
  rcases le_total 0 x with hx|hx
  · rcases le_total 0 y with hy|hy
    · apply cone_eval h₁ hx hy (show 0 ≤ 2*(1-20/19*y) by linarith)
      ext <;> simp [east,upE,axis]
      ring
    · apply cone_eval h₃ hx (neg_nonneg.mpr hy) (by norm_num : (0:ℝ) ≤ 2)
      ext <;> norm_num [east,down,axis]
  rcases le_total 0 (y-13/200*x) with hy|hy
  · apply cone_eval h₂ (neg_nonneg.mpr hx) hy
      (show 0 ≤ 2*(1-100/99*(y-13/200*x)) by linarith)
    ext <;> simp [west,upW,axis] <;> ring
  · apply cone_eval h₄ (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) (by norm_num : (0:ℝ) ≤ 2)
    ext <;> norm_num [west,down,axis]
    ring

end Charts.Origin
end PositiveCycles
