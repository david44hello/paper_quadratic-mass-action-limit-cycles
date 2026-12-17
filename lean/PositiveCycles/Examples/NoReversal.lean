/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Crossings
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! # A barrier to reversal of angular motion along a periodic orbit -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Strip

open Set Topology Filter

variable {H W V : ℝ → ℝ} {t T : ℝ}

theorem forward (hc : Continuous H) (hw : Continuous W) (hp : Function.Periodic H T) (ht : 0 < T)
    (hd : ∀ s, HasDerivAt H (V s) s) (hn : ∀ s, H s ≤ 0 → W s ≠ 0)
    (hs : ∀ s, H s = 0 → 0 < W s*V s) (hpos : ∃ a, 0 < H a)
    (h₀ : H t ≤ 0) (h₁ : W t < 0) : False := by
  obtain ⟨a,ha⟩ := hpos
  obtain ⟨n,hn'⟩ := exists_nat_gt ((t-a)/T)
  let b := a+n*T
  have htb : t ≤ b := by unfold b; linarith [(div_lt_iff₀ ht).mp hn']
  let K := {s | H s ≤ 0} ∩ {s | W s ≤ 0}
  have hk : IsClosed K := (isClosed_le hc continuous_const).inter (isClosed_le hw continuous_const)
  have hb : 0 < H b := by
    unfold b
    rw [hp.nat_mul n a]
    exact ha
  apply hb.not_ge
  suffices h : Icc t b ⊆ K from (h (right_mem_Icc.mpr htb)).1
  apply (hk.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ⟨h₀,h₁.le⟩
  rintro s ⟨⟨hh,hw'⟩,_⟩
  change H s ≤ 0 at hh
  have hws : W s < 0 := lt_of_le_of_ne hw' (hn s hh)
  have he : ∀ᶠ u in 𝓝[>] s, H u < 0 := by
    rcases lt_or_eq_of_le hh with h|h
    · exact (hc.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    · have hv := neg_of_mul_pos_right (hs s h) hws.le
      have hu := Slices.up_of_pos (hd s).neg (by simp [h]) (neg_pos.mpr hv)
      exact hu.2.mono fun _ hu' => neg_pos.mp hu'
  filter_upwards [he,(hw.continuousAt.eventually (gt_mem_nhds hws)).filter_mono
    nhdsWithin_le_nhds] with u huu huw
  exact ⟨huu.le,huw.le⟩

theorem no_reversal (hc : Continuous H) (hw : Continuous W) (hp : Function.Periodic H T)
    (ht : 0 < T) (hd : ∀ s, HasDerivAt H (V s) s) (hn : ∀ s, H s ≤ 0 → W s ≠ 0)
    (hs : ∀ s, H s = 0 → 0 < W s*V s) (hpos : ∃ a, 0 < H a) (t : ℝ) :
    0 < H t := by
  by_contra! h
  rcases (hn t h).lt_or_gt with h'|h'
  · exact forward hc hw hp ht hd hn hs hpos h h'
  · obtain ⟨a,ha⟩ := hpos
    apply forward (H := fun s => H (0-s)) (W := fun s => -W (0-s)) (V := fun s => -V (0-s))
      (t := -t) (by fun_prop) (by fun_prop) (hp.const_sub 0) ht
    · exact fun s => (hd (0-s)).comp_const_sub 0 s
    · exact fun s hu => neg_ne_zero.mpr (hn _ hu)
    · intro s he
      rw [neg_mul_neg]
      exact hs _ he
    · exact ⟨-a,by simpa using ha⟩
    · simpa using h
    · simpa using h'

end Strip

end PositiveCycles.Examples
