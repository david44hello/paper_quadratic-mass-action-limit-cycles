/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Barrier
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Comparing speeds up to the earlier turn -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

def gap (U u : ℝ → ℝ) (t : ℝ) := half U t - half u t

theorem gap_cont {l : ℝ → ℝ} (h : Wing s k T m u) (H : Wing s l T M U) (hm : m ≤ M) :
    ContinuousOn (gap U u) (Icc T m) :=
  (H.ch.mono (Icc_subset_Icc le_rfl hm)).sub h.ch

theorem diff_est {x y : ℝ} (hs : s = 1 ∨ s = -1) (hx : c*√(M-t) ≤ x)
    (hp : 0 < c*√(M-t)) (hy : 0 ≤ y) (hh : x ≤ y) :
    s*(x-y) ≤ -(coeff c M t * (x^2/2-y^2/2)) := by
  have hs' : s*(x-y) ≤ y-x := by rcases hs with h|h <;> rw [h] <;> linarith
  refine hs'.trans ?_
  rw [coeff,div_mul_eq_mul_div,← neg_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hh),
    mul_nonneg hy (sub_nonneg.mpr hh)]

theorem wing_le {l : ℝ → ℝ} (h : Wing s k T m u) (H : Wing s l T M U)
    (hm : m ≤ M) (hk : ∀ t ∈ Icc T m, k t ≤ l t) (d : Strip l T b) (hM : M ≤ b)
    (ht : t ∈ Icc T m) : u t ≤ U t := by
  let w := weight d.c M
  have wp := weight_pos d.c M
  have hc : ContinuousOn (fun x => gap U u x / w x) (Icc T m) :=
    (gap_cont h H hm).div (weight_cont _ _).continuousOn (fun x _ => (wp _).ne')
  have he : 0 ≤ gap U u m / w m := by
    rw [gap,h.end_half,sub_zero]
    exact div_nonneg (by unfold half; positivity) (wp _).le
  have hd (x) (hx : x ∈ Ioo T m) (hn : gap U u x / w x < 0) :
      ∃ D ≤ 0, HasDerivAt (fun x => gap U u x / w x) D x := by
    have hx' : x ∈ Ioo T M := ⟨hx.1,hx.2.trans_le hm⟩
    have hy := Ioo_subset_Icc_self hx
    have hu := h.nonneg hy
    have hh := H.nonneg (Ioo_subset_Icc_self hx')
    have hn' : gap U u x < 0 := by simpa using (div_lt_iff₀ (wp x)).mp hn
    have hlt := (half_le hh hu).mp (sub_nonpos.mp hn'.le)
    have hp := mul_pos d.small (sqrt_pos.mpr (sub_pos.mpr hx'.2))
    have h₁ := diff_est H.sign (H.lower d hM (Ioo_subset_Icc_self hx')) hp hu hlt
    have h₂ : s*U x-l x-(s*u x-k x) ≤ -(coeff d.c M x*gap U u x) := by
      unfold gap half
      linarith only [h₁,hk x hy]
    have h₃ : HasDerivAt (gap U u) (s*U x-l x-(s*u x-k x)) x :=
      (H.deriv x hx').sub (h.deriv x hx)
    refine ⟨_,?_,h₃.div (weight_deriv d.c hx'.2) (wp _).ne'⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right h₂ (wp x).le]
  have hh := backward_barrier hc he hd ht
  apply (half_le (h.nonneg ht) (H.nonneg ⟨ht.1,ht.2.trans hm⟩)).mp
  have hn : 0 ≤ gap U u t := by simpa using (le_div_iff₀ (wp t)).mp hh
  exact sub_nonneg.mp hn

theorem unique_half (d : Strip k T M) (hm : m ≤ M)
    (h : Wing s k T m u) (H : Wing s k T m U) (ht : t ∈ Icc T m) :
    half u t = half U t := by
  have he : u t = U t := le_antisymm (wing_le h H le_rfl (fun _ _ => le_rfl) d hm ht)
    (wing_le H h le_rfl (fun _ _ => le_rfl) d hm ht)
  rw [half,half,he]

end Turns
end PositiveCycles
