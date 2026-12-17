/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Scale
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Ordering the logarithmic slopes on the common interval -/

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

theorem Coupled.slope_le (d : Coupled L R) (hρ : 1 < ρ) (he : ρ*m = n')
    (hl : m < m') (hr : n < n') (hI : m' ≤ I) (hJ : n' ≤ J)
    (h₁ : Wing s l T m u) (h₂ : Wing s l T m' U)
    (h₃ : Wing s r T n w) (h₄ : Wing s r T n' W)
    (ht : t ∈ Icc T m) (hx : ρ*t ∈ Icc T n) :
    slope U u t ≤ slope W w (ρ*t)*ρ := by
  have hp := zero_lt_one.trans hρ
  have hu := wing_le h₁ h₂ hl.le (fun _ _ => le_rfl) L.toStrip hI ht
  have hw := wing_le h₃ h₄ hr.le (fun _ _ => le_rfl) R.toStrip hJ hx
  have hs := d.scaled_le hρ he (hl.le.trans hI) hJ h₁ h₄ ht
  have ha := add_pos_of_pos_of_nonneg (h₂.pos _ ⟨ht.1,ht.2.trans_lt hl⟩) (h₁.nonneg ht)
  have hb := add_pos_of_pos_of_nonneg (h₄.pos _ ⟨hx.1,hx.2.trans_lt hr⟩) (h₃.nonneg hx)
  rw [slope,slope,div_mul_eq_mul_div,div_le_div_iff₀ ha hb]
  linarith only [hs,hw,mul_le_mul_of_nonneg_right hu hp.le]

variable {X : Jump l T I} {Y : Jump r T J}

theorem prefix_bound (d : Coupled X.f Y.f) (hρ : 1 < ρ) (he : ρ*X.i = Y.j)
    (ht : T ≤ b) (hb : b ≤ X.i) (hy : ρ*b < Y.i) :
    X.S T ≤ Y.S (ρ*T) + X.S b := by
  have hp := zero_lt_one.trans hρ
  have hx : Icc T b ⊆ Icc T X.i := Icc_subset_Icc le_rfl hb
  have hmaps : MapsTo (fun t => ρ*t) (Icc T b) (Icc T Y.i) := by
    intro t h
    exact ⟨(scaled_mem d.pos hρ he (hx h)).1,
      (mul_le_mul_of_nonneg_left h.2 hp.le).trans hy.le⟩
  have hc : ContinuousOn (fun t => Y.S (ρ*t) - X.S t) (Icc T b) :=
    (Y.cs.comp (by fun_prop : ContinuousOn (fun t => ρ*t) (Icc T b)) hmaps).sub (X.cs.mono hx)
  have hd : AntitoneOn (fun t => Y.S (ρ*t) - X.S t) (Icc T b) := by
    apply dec hc
    intro t h
    have ha : t ∈ Ioo T X.i := ⟨h.1,h.2.trans_le hb⟩
    have hu : ρ*t ∈ Ioo T Y.i := ⟨h.1.trans_le
      (le_mul_of_one_le_left (d.pos.trans h.1).le hρ.le),
      (mul_lt_mul_of_pos_left h.2 hp).trans hy⟩
    have h₁ := X.f.curve _ X.hi
    have h₂ := X.f.curve _ X.hj
    have h₃ := Y.f.curve _ Y.hi
    have h₄ := Y.f.curve _ Y.hj
    have hA : X.A t ≤ Y.A (ρ*t)*ρ := d.slope_le hρ he X.lt Y.lt X.high Y.high
      h₁.up h₂.up h₃.up h₄.up (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hu)
    have hB : X.B t ≤ Y.B (ρ*t)*ρ := d.slope_le hρ he X.lt Y.lt X.high Y.high
      h₁.down h₂.down h₃.down h₄.down (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hu)
    have hr : HasDerivAt (fun t : ℝ => ρ*t) ρ t := by
      simpa only [mul_one] using! (hasDerivAt_id' t).const_mul ρ
    refine ⟨_,?_,((Y.ds hu).comp t hr).sub (X.ds ha)⟩
    linarith only [hA,hB]
  have hh := hd (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hn : 0 ≤ Y.S (ρ*b) := Y.nonneg (hmaps (right_mem_Icc.mpr ht))
  linarith only [hh,hn]

end Turns
end PositiveCycles
