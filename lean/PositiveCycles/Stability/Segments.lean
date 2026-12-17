/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Stability.SectionMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Finite concatenations of contracting return segments -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Stability

open Section LocalFlow Examples

variable {f : Field} {x y z : Point} {s b r q δ : ℝ} {U V : Set Point}

/-- The solution actually exists at the specified time and lies in the given set. -/
def InAt (f : Field) (x : Point) (U : Set Point) (t : ℝ) :=
  ExistsAt f x t ∧ flow f x t ∈ U

structure Reaches (f : Field) (x y : Point) (U : Set Point) (b : ℝ) : Prop where
  pos : 0 < b
  endpoint : flow f x b = y
  stays : ∀ t ∈ Icc 0 b, InAt f x U t

theorem Reaches.extend (h : Reaches f x y U b) {t : ℝ} (ht : b ≤ t)
    (hp : InAt f y V (t-b)) : InAt f x V t := by
  have hx := (h.stays b (right_mem_Icc.mpr h.pos.le)).1
  rw [← h.endpoint] at hp
  obtain ⟨he,hm⟩ := connect h.pos.le (sub_nonneg.mpr ht) hx hp.1
  rw [add_sub_cancel] at he hm
  exact ⟨he,hm.symm ▸ hp.2⟩

theorem Reaches.eventually (h : Reaches f x y U b)
    (hp : ∀ᶠ t in atTop, InAt f y V t) : ∀ᶠ t in atTop, InAt f x V t := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (a+b)] with t ht ht'
  exact h.extend ht (ha _ (le_sub_iff_add_le.mpr ht'))

/-- Each crossing takes positive time bounded away from zero, and shrinks
the absolute section coordinate by a common factor less than one. -/
structure Steps (f : Field) (x : Point) (U : Set Point) (r q δ : ℝ) : Prop where
  radius : 0 < r
  factor : q ∈ Ioo 0 1
  duration : 0 < δ
  move : ∀ s, |s| < r → ∃ u b, |u| ≤ q * |s| ∧ δ ≤ b ∧
    Reaches f (point x s) (point x u) U b

namespace Steps

theorem invariant (h : Steps f x U r q δ) (hs : |s| < r)
    {u : ℝ} (hu : |u| ≤ q * |s|) : |u| < r :=
  lt_of_le_of_lt (hu.trans (mul_le_of_le_one_left (abs_nonneg _) h.factor.2.le)) hs

theorem confined (h : Steps f x U r q δ) (hs : |s| < r) (t : ℝ) (ht : 0 ≤ t) :
    InAt f (point x s) U t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  have hb := ((div_lt_iff₀ h.duration).mp hn).le
  clear hn
  induction n generalizing s t with
  | zero =>
    obtain ⟨u,b,_,_,hh⟩ := h.move s hs
    exact hh.stays t ⟨ht,(show t ≤ 0 by simpa using hb).trans hh.pos.le⟩
  | succ n ih =>
    obtain ⟨u,b,hu,hb',hh⟩ := h.move s hs
    rcases le_or_gt t b with he|he
    · exact hh.stays t ⟨ht,he⟩
    rw [Nat.cast_succ,add_mul,one_mul] at hb
    exact hh.extend he.le (ih (h.invariant hs hu) (t-b) (sub_nonneg.mpr he.le) (by linarith))

/-- After finitely many returns, the solution stays in any smaller trapping tube. -/
theorem approaches {r' q' δ' : ℝ} (h : Steps f x U r q δ) (k : Steps f x V r' q' δ')
    (hs : |s| < r) : ∀ᶠ t in atTop, InAt f (point x s) V t := by
  have hl : Tendsto (fun n : ℕ => q^n * |s|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.factor.1.le h.factor.2).mul_const |s|
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds k.radius)).exists
  change q^n * |s| < r' at hn
  clear hl
  induction n generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact (eventually_ge_atTop (0:ℝ)).mono fun t ht => k.confined hn t ht
  | succ n ih =>
    obtain ⟨u,b,hu,_,hh⟩ := h.move s hs
    apply hh.eventually
    apply ih (h.invariant hs hu)
    rw [pow_succ,mul_assoc] at hn
    exact (mul_le_mul_of_nonneg_left hu (pow_nonneg h.factor.1.le n)).trans_lt hn

end Steps

end Stability
end PositiveCycles
