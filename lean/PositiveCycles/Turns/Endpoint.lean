/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Integral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Exponential bounds for a half-square with a fixed turn -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

open Strip
variable {n : ℝ}

theorem Wing.envelope (h : Wing s k T n U) (d : Strip k T M) (hn : n ≤ M)
    (ht : t ∈ Icc T n) :
    half U t / weight d.c n t ≤ B k T M n - B k T M t ∧
      B k T M n - B k T M t ≤ weight d.c n t * half U t := by
  let w := weight d.c n
  let A := coeff d.c n
  have wp := weight_pos d.c n
  have wc : ContinuousOn w (Icc T n) := (weight_cont _ _).continuousOn
  have bc := d.cb.mono (Icc_subset_Icc le_rfl hn)
  have est (x) (hx : x ∈ Ioo T n) :
      - (A x * half U x) ≤ s*U x ∧ s*U x ≤ A x * half U x := by
    have he : U x ≤ A x * half U x :=
      cone (mul_pos d.small (sqrt_pos.mpr (sub_pos.mpr hx.2)))
        (h.lower d hn (Ioo_subset_Icc_self hx))
    have hp := h.pos _ (Ioo_subset_Ico_self hx)
    rcases h.sign with e|e <;> rw [e] <;> constructor <;> linarith
  have bound (x) (hx : x ∈ Ioo T n) : k x ≤ w x*k x :=
    le_mul_of_one_le_left (d.pos.2 _ ⟨hx.1.le,hx.2.le.trans hn⟩).le (weight_one d.small n x)
  have hi : MonotoneOn (fun x => half U x / w x + B k T M x) (Icc T n) := by
    apply inc ((h.ch.div wc (fun x _ => (wp x).ne')).add bc)
    intro x hx
    have hw : HasDerivAt w (-A x * w x) x := weight_deriv d.c hx.2
    refine ⟨_,?_,((h.deriv x hx).div hw (wp x).ne').add (d.db ⟨hx.1.le,hx.2.le.trans hn⟩)⟩
    apply neg_le_iff_add_nonneg'.mp
    rw [← neg_div,div_le_iff₀ (sq_pos_of_pos (wp x))]
    linarith only [mul_le_mul_of_nonneg_right (est x hx).1 (wp x).le,
      mul_le_mul_of_nonneg_right (bound x hx) (wp x).le]
  have hl : AntitoneOn (fun x => w x * half U x + B k T M x) (Icc T n) := by
    apply dec ((wc.mul h.ch).add bc)
    intro x hx
    have hw : HasDerivAt w (-A x * w x) x := weight_deriv d.c hx.2
    refine ⟨_,?_,(hw.mul (h.deriv x hx)).add (d.db ⟨hx.1.le,hx.2.le.trans hn⟩)⟩
    linarith only [mul_le_mul_of_nonneg_left (est x hx).2 (wp x).le,bound x hx]
  have h₁ := hi ht (right_mem_Icc.mpr h.length.le) ht.2
  have h₂ := hl ht (right_mem_Icc.mpr h.length.le) ht.2
  simp only [h.end_half,zero_div,zero_add,mul_zero] at h₁ h₂
  exact ⟨le_sub_iff_add_le.mpr h₁,sub_le_iff_le_add.mpr h₂⟩

end Turns
end PositiveCycles
