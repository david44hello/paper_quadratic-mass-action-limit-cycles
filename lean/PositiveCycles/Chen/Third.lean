/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Outer
public import PositiveCycles.Chen.Tiny
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The outer origin cycle beyond the two small cycles -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Energy

def exterior (t : ℝ) := {z | level t ≤ E z ∨ scale ≤ r2 z}

theorem exterior_inward {t : ℝ} (ht : SmallRadius t) (hr : Rising t) :
    Turn.Inward near.field.eval (exterior t) := by
  intro γ hz hd
  rcases lt_or_ge scale (r2 (γ 0)) with h|h
  · have hp := (cr2.continuousAt.comp hd.continuousAt).eventually (lt_mem_nhds h)
    exact (hp.filter_mono nhdsWithin_le_nhds).mono fun _ he => Or.inr he.le
  have hb : level t ≤ E (γ 0) := by
    rcases hz with h₁|h₁
    · exact h₁
    exact le_of_not_gt fun hn => (strict ht h hn.le).not_ge h₁
  have hh := positive_right ((along hd).sub_const (level t)) (sub_nonneg.mpr hb)
    (fun he => rise ht h (sub_eq_zero.mp he) hr)
  exact hh.mono fun _ he => Or.inl (sub_nonneg.mp he.le)

theorem exterior_axis {t y : ℝ} (ht : SmallRadius t) (hy : y < 0) :
    (0,y) ∈ exterior t ↔ y ≤ -t := by
  have hr : r2 (0,y) = (-y)^2 := by simp [r2,R]
  rcases le_total (1/10^9) (-y) with h|h
  · exact iff_of_true (Or.inr (hr.symm ▸ pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10^9) h 2 :
      scale ≤ r2 (0,y))) (by linarith [ht.2])
  have hx : -y ∈ Icc 0 (1/10^9 : ℝ) := ⟨(neg_pos.mpr hy).le,h⟩
  have he : E (0,y) = level (-y) := by simp [level]
  constructor
  · rintro (h₁|h₁)
    · rw [he] at h₁
      linarith [(increasing.le_iff_le (small ht) hx).mp h₁]
    · rw [hr] at h₁
      have hs : 1/10^9 ≤ -y := (sq_le_sq₀ (by norm_num) hx.1).mp h₁
      linarith [ht.2]
  intro h₁
  left
  rw [he]
  exact increasing.monotoneOn (small ht) hx (by linarith)

def outerBand (t : ℝ) (ht : SmallRadius t) (hr : Rising t) : Shape.Band near where
  K := near.region ∩ exterior t
  U := -t
  interval := ⟨by simp only [near]; linarith [ht.2],neg_neg_of_pos ht.1⟩
  compact := near.compact_region.inter_right
    ((isClosed_le continuous_const cE).union (isClosed_le continuous_const cr2))
  sub := fun _ h => h.1
  away := by
    rintro z ⟨_,hz⟩
    change 0 < r2 z
    have hp : 0 < scale := by norm_num [scale]
    rcases le_total scale (r2 z) with he|he
    · exact hp.trans_le he
    rcases hz with h|h
    · linarith only [(estimates he).2.1,h,level_pos ht]
    · exact hp.trans_le h
  inward := by
    rintro γ ⟨ha,hb⟩ hd
    exact (near.inward_region γ ha hd).and (exterior_inward ht hr γ hb hd)
  axis := by
    intro y hy
    rw [Set.mem_inter_iff,near.on_axis (by linarith),exterior_axis ht hy]
    rfl

end Energy

theorem third :
    ∃ D : Orbit, ∃ y ∈ Ioc (-(1/3):ℝ) (-(1/10^11)), Marked D y := by
  let B := Energy.outerBand (1/10^11) (by norm_num [Energy.SmallRadius])
    (by norm_num [Energy.Rising,u,v])
  obtain ⟨D,hD,y,hy,hx,he⟩ := B.cycle
  refine ⟨D,y,⟨?_,hy.2⟩,hD,hx,he⟩
  have hh : -(1:ℝ)/3 < y := hy.1
  linarith

end Charts.Chen
end PositiveCycles
