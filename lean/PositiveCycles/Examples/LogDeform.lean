/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.LoopLog
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Tactic.Linarith

/-! # Periodic logarithms along nonvanishing deformations -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace ChordZero

open Set Filter Topology Slices

variable {T : ℝ}

theorem transfer_log {u : ℝ → ℝ → ℂ} (hc : Continuous (Function.uncurry u))
    (hp : ∀ s, Function.Periodic (u s) T) (ht : 0 < T)
    {a b : ℝ} (hab : a ≤ b) (hn : ∀ s ∈ Icc a b, ∀ t, u s t ≠ 0) :
    LogLoop (u a) T ↔ LogLoop (u b) T := by
  have hu (s : ℝ) : Continuous (u s) := hc.comp (continuous_const.prodMk continuous_id)
  refine isPreconnected_Icc.induction₂ (fun s r => LogLoop (u s) T ↔ LogLoop (u r) T)
    ?_ (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  intro s hs
  have hv : ∀ᶠ r in 𝓝 s, ∀ t ∈ Icc (0:ℝ) T, ‖u r t-u s t‖ < ‖u s t‖ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hh : Continuous (fun z : ℝ × ℝ => ‖u s z.2‖ - ‖u z.1 z.2 - u s z.2‖) :=
      (hu s |>.comp continuous_snd).norm.sub (hc.sub ((hu s).comp continuous_snd)).norm
    have h₀ : 0 < ‖u s t‖ - ‖u s t-u s t‖ := by simpa using norm_pos_iff.mpr (hn s hs t)
    filter_upwards [(hh.tendsto (s,t)).eventually (lt_mem_nhds h₀)] with z hz
    exact sub_pos.mp hz
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds] with r hr
  apply LogLoop.close_iff (hu s) (hu r) (hp s) (hp r)
  intro t
  have he := hr _ (Ico_subset_Icc_self (toIcoMod_mem_Ico' ht t))
  simpa only [toIcoMod,(hp r).sub_zsmul_eq,(hp s).sub_zsmul_eq] using he

theorem antipodal {u : ℝ → ℂ} (h : ∀ t, u (t+T/2) = -u t) :
    ¬ LogLoop u T := by
  rintro ⟨g,hg,hp,he⟩
  let d := fun t => g (t+T/2) - g t
  have hd : Continuous d := by unfold d; fun_prop
  have hex (t) : Complex.exp (d t) = -1 := by
    have hn : u t ≠ 0 := (he t) ▸ Complex.exp_ne_zero _
    unfold d
    rw [Complex.exp_sub,he,he,h,neg_div,div_self hn]
  have hc : d 0 = d (T/2) :=
    Complex.isCoveringMap_exp.const_of_comp hd
      (fun a b => Subtype.ext ((hex a).trans (hex b).symm)) _ _
  have hz : d (T/2) = -d 0 := by
    simp only [d,zero_add,add_halves,show g T = g 0 by simpa using hp 0,neg_sub]
  have heq : d 0 = 0 := by
    have he' : 2*d 0 = 0 := by rw [two_mul,← sub_neg_eq_add,← hz,← hc,sub_self]
    exact (mul_eq_zero.mp he').resolve_left two_ne_zero
  have ht := hex 0
  rw [heq,Complex.exp_zero] at ht
  norm_num at ht

end ChordZero

end PositiveCycles.Examples
