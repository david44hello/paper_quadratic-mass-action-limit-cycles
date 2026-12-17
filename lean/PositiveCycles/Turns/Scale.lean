/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Equal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Compression of the longer turn onto the shorter one -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

variable {I J i j m' n n' : ℝ} {l r : ℝ → ℝ}
  {L : Family l T I} {R : Family r T J}
variable {ρ : ℝ} {w W : ℝ → ℝ}

def compress (ρ : ℝ) (u : ℝ → ℝ) (t : ℝ) := u (ρ*t)/ρ

theorem scaled_mem (hT : 0 < T) (hρ : 1 < ρ) (he : ρ*m = n) (ht : t ∈ Icc T m) :
    ρ*t ∈ Icc T n := by
  have hp := zero_lt_one.trans hρ
  exact ⟨ht.1.trans (le_mul_of_one_le_left (hT.le.trans ht.1) hρ.le),
    (mul_le_mul_of_nonneg_left ht.2 hp.le).trans_eq he⟩

theorem scale (hT : 0 < T) (hρ : 1 < ρ) (hm : T < m) (he : ρ*m = n)
    (h : Wing s k T n u) : Wing s (compress ρ k) T m (compress ρ u) := by
  have hp := zero_lt_one.trans hρ
  have hc : Continuous (fun t : ℝ => ρ*t) := by fun_prop
  have ht : MapsTo (fun t => ρ*t) (Icc T m) (Icc T n) :=
    fun _ hx => scaled_mem hT hρ he hx
  refine ⟨h.sign,hm,(h.cont.comp hc.continuousOn ht).div_const _,?_,?_,?_⟩
  · intro t h₁
    exact div_pos (h.pos _ ⟨(ht (Ico_subset_Icc_self h₁)).1,
      (mul_lt_mul_of_pos_left h₁.2 hp).trans_eq he⟩) hp
  · simp [compress,he,h.zero]
  · intro t h₁
    have hv : ρ*t ∈ Ioo T n :=
      ⟨h₁.1.trans_le (le_mul_of_one_le_left (hT.trans h₁.1).le hρ.le),
        (mul_lt_mul_of_pos_left h₁.2 hp).trans_eq he⟩
    have hd := ((h.deriv _ hv).comp t ((hasDerivAt_id' t).const_mul ρ)).div_const (ρ^2)
    convert hd using 1
    · funext x
      simp only [half,compress,Function.comp_apply]
      ring
    · unfold compress
      field_simp

theorem Coupled.scaled_le (d : Coupled L R) (hρ : 1 < ρ) (he : ρ*m = n)
    (hI : m ≤ I) (hJ : n ≤ J) (hl : Wing s l T m u) (hr : Wing s r T n w)
    (ht : t ∈ Icc T m) : w (ρ*t) ≤ u t * ρ := by
  have hp := zero_lt_one.trans hρ
  apply (div_le_iff₀ hp).mp
  refine wing_le (scale d.pos hρ hl.length he hr) hl le_rfl ?_ L.toStrip hI ht
  intro x hx
  have h₁ := scaled_mem d.pos hρ he hx
  have h₂ := le_mul_of_one_le_left (d.pos.le.trans hx.1) hρ.le
  have h₃ := h₁.2.trans hJ
  have h₄ := d.ratio ⟨hx.1,h₂.trans h₃⟩ ⟨h₁.1,h₃⟩ h₂
  refine le_trans ?_ (d.le x ⟨hx.1,hx.2.trans hI⟩ (h₂.trans h₃))
  have hv := d.pos.trans_le hx.1
  change r (ρ*x)/ρ ≤ r x
  rw [div_le_iff₀ hp]
  have hh := (div_le_div_iff₀ (mul_pos hp hv) hv).mp h₄
  apply le_of_mul_le_mul_right _ hv
  linarith only [hh]

end Turns
end PositiveCycles
