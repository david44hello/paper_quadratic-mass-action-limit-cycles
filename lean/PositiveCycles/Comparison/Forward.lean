/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Dip
import Mathlib.Tactic.Linarith

/-! # Weak speed order up to the common cut -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Turns (half)
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}
variable {B T : ℝ} {X Y Z : ℝ → ℝ}

theorem forward {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 T)) (h₀ : 0 < F 0)
    (hu : ∀ r ∈ Ioo 0 T, F r = 0 → Slices.Up F r) (ht : t ∈ Icc 0 T) : 0 ≤ F t := by
  have hs : IsClosed ({x | 0 ≤ F x} ∩ Icc 0 t) :=
    by
      rw [inter_comm]
      exact isClosed_Icc.isClosed_le continuousOn_const (hc.mono (Icc_subset_Icc_right ht.2))
  change t ∈ {x | 0 ≤ F x}
  refine hs.mem_of_ge_of_forall_exists_gt h₀.le ht.1 ?_
  rintro r ⟨(hr : 0 ≤ F r),hl,hh⟩
  have hp : ∀ᶠ x in 𝓝[>] r, 0 < F x := by
    rcases hr.eq_or_lt with he|he
    · have hl' := hl.lt_of_ne (by rintro rfl; exact h₀.ne he)
      exact (hu _ ⟨hl',hh.trans_le ht.2⟩ he.symm).2
    · have hm : Icc (0:ℝ) T ∈ 𝓝[>] r :=
        mem_of_superset (Ioc_mem_nhdsGT (hh.trans_le ht.2))
          (fun _ hx => ⟨hl.trans hx.1.le,hx.2⟩)
      have hle : 𝓝[>] r ≤ 𝓝[Icc 0 T] r := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm)
      exact ((hc r ⟨hl,hh.le.trans ht.2⟩).eventually (lt_mem_nhds he)).filter_mono hle
  obtain ⟨y,hy,hy'⟩ := (hp.and (show ∀ᶠ y in 𝓝[>] r, y ∈ Ioo r t from Ioo_mem_nhdsGT hh)).exists
  exact ⟨y,hy.le,hy'.1,hy'.2.le⟩

theorem Cut.speeds (d : Cut L R lo hi β u T)
    (hx : Turns.Wing σ d.left.k 0 m x) (hz : Turns.Wing σ d.right.k 0 n z)
    (hm : T < m) (hn : T < n) (hzero : z 0 < x 0) (ht : t ∈ Icc 0 T) : z t ≤ x t := by
  have hl : Icc 0 T ⊆ Icc 0 m := Icc_subset_Icc_right hm.le
  have hr : Icc 0 T ⊆ Icc 0 n := Icc_subset_Icc_right hn.le
  have h₀ : 0 < half x 0 - half z 0 := by
    unfold half
    exact sub_pos.mpr (div_lt_div_of_pos_right
      (sq_lt_sq' (by linarith only [hz.pos _ ⟨le_rfl,hz.length⟩,hzero]) hzero) (by norm_num))
  apply (Turns.half_le (hz.nonneg (hr ht)) (hx.nonneg (hl ht))).mp
  apply sub_nonneg.mp
  refine forward (F := half x - half z) ((hx.ch.mono hl).sub (hz.ch.mono hr)) h₀ ?_ ht
  intro r hs he
  have h₁ := hl (Ioo_subset_Icc_self hs)
  have h₂ := hr (Ioo_subset_Icc_self hs)
  change half x r - half z r = 0 at he
  have heq := sub_eq_zero.mp he
  have hh : x r = z r :=
    le_antisymm ((Turns.half_le (hx.nonneg h₁) (hz.nonneg h₂)).mp heq.le)
      ((Turns.half_le (hz.nonneg h₂) (hx.nonneg h₁)).mp heq.ge)
  apply Slices.up_of_pos ((hx.deriv _ ⟨hs.1,hs.2.trans hm⟩).sub
    (hz.deriv _ ⟨hs.1,hs.2.trans hn⟩)) he
  rw [hh]
  linarith only [d.before hs]

end Comparison
end PositiveCycles
