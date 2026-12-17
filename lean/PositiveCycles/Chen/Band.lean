/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Levels
public import PositiveCycles.Chen.Spin
public import PositiveCycles.Examples.Trapping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Two strictly separated local energy boundaries -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Energy
variable {l h : ℝ} {z : Point}

def band (l h : ℝ) := {z | level l ≤ E z ∧ E z ≤ level h ∧ r2 z ≤ scale}

theorem in_disk (hz : r2 z ≤ scale) : |z.1| ≤ 1/10^9 ∧ |z.2| ≤ 1/10^9 := by
  unfold r2 R scale at hz
  exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg z.2]) (by norm_num),
    abs_le_of_sq_le_sq (by linarith [sq_nonneg z.1]) (by norm_num)⟩

theorem compact (l h : ℝ) : IsCompact (band l h) := by
  have hc : IsClosed (band l h) :=
    (isClosed_le continuous_const cE).inter
      ((isClosed_le cE continuous_const).inter (isClosed_le cr2 continuous_const))
  apply IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-(1/10^9):ℝ) (1/10^9) ×ˢ Icc (-(1/10^9):ℝ) (1/10^9))) hc
  intro z hz
  obtain ⟨hx,hy⟩ := in_disk hz.2.2
  exact ⟨abs_le.mp hx,abs_le.mp hy⟩

theorem band_axis (hl : SmallRadius l) (hh : SmallRadius h) {y : ℝ} (hy : y < 0) :
    (0,y) ∈ band l h ↔ y ∈ Icc (-h) (-l) := by
  have he : E (0,y) = level (-y) := by simp [level]
  have hr : r2 (0,y) = (-y)^2 := by simp [r2,R]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have ht : -y ∈ Icc (0:ℝ) (1/10^9) := ⟨(neg_pos.mpr hy).le,
      (sq_le_sq₀ (neg_pos.mpr hy).le (by norm_num)).mp (hr.symm.trans_le h₃)⟩
    rw [he] at h₁ h₂
    have ha := (increasing.le_iff_le (small hl) ht).mp h₁
    have hb := (increasing.le_iff_le ht (small hh)).mp h₂
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    have ht : -y ∈ Icc (0:ℝ) (1/10^9) := ⟨(neg_pos.mpr hy).le,by linarith [(small hh).2]⟩
    unfold band
    simp only [mem_ofPred_eq,he,hr]
    exact ⟨increasing.monotoneOn (small hl) ht (by linarith),
      increasing.monotoneOn ht (small hh) (by linarith),pow_le_pow_left₀ ht.1 ht.2 2⟩

theorem spin_pos (hl : SmallRadius l) (hz : z ∈ band l h) : 0 < near.W z.1 z.2 := by
  obtain ⟨hx,hy⟩ := in_disk hz.2.2
  apply near.small_angle (by linarith [(abs_le.mp hx).2]) (by linarith [(abs_le.mp hy).1])
  change 0 < r2 z
  linarith only [level_pos hl,hz.1,(estimates hz.2.2).2.1]

structure Direction (f : Field) (s l h : ℝ) : Prop where
  sign : s = 1 ∨ s = -1
  vertical : ∀ y, (f.eval (0,y)).2 = 0
  spin_eq : ∀ z, spin f s z = near.W z.1 z.2
  drive : ∀ γ : ℝ → Point, HasDerivAt γ (f.eval (γ 0)) 0 → r2 (γ 0) ≤ scale →
    ∃ b, HasDerivAt (E ∘ γ) b 0 ∧ (E (γ 0) = level l → 0 < b) ∧
      (E (γ 0) = level h → b < 0)

def localTrap {f : Field} {s : ℝ} (hl : SmallRadius l) (hh : SmallRadius h)
    (hlt : l < h) (dir : Direction f s l h) : Trap f where
  K := band l h
  L := -h
  U := -l
  s := s
  sign := dir.sign
  interval := ⟨neg_lt_neg hlt,neg_neg_of_pos hl.1⟩
  compact := compact l h
  axis := band_axis hl hh
  vertical := dir.vertical
  wpos z hz := by rw [dir.spin_eq]; exact spin_pos hl hz
  inward := by
    rintro γ ⟨ha,hb,hc⟩ hd
    obtain ⟨b,he,h₁,h₂⟩ := dir.drive γ hd hc
    have hl' := positive_right (he.sub_const (level l)) (sub_nonneg.mpr ha)
      (fun he' => h₁ (sub_eq_zero.mp he'))
    have hh' := positive_right (he.const_sub (level h)) (sub_nonneg.mpr hb)
      (fun he' => neg_pos.mpr (h₂ (sub_eq_zero.mp he').symm))
    have h₃ := (cr2.continuousAt.comp hd.continuousAt).eventually
      (gt_mem_nhds (strict hh hc hb))
    filter_upwards [hl',hh',h₃.filter_mono nhdsWithin_le_nhds] with t ht ht' ht''
    exact ⟨sub_nonneg.mp ht.le,sub_nonneg.mp ht'.le,ht''.le⟩
  edge := by
    intro γ he hd ha
    obtain ⟨b,hb,_,hs⟩ := dir.drive γ hd (ha 0).2.2
    have hm : IsLocalMax (E ∘ γ) 0 := by
      apply Eventually.of_forall
      intro t
      change E (γ t) ≤ E (γ 0)
      rw [he]
      exact (ha t).2.1
    exact (hs (by rw [he]; rfl)).ne (hm.hasDerivAt_eq_zero hb)

end Energy

end Charts.Chen
end PositiveCycles
