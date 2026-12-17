/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.ChartWinding
public import PositiveCycles.Quadrant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Strict face coefficients and quantitative positivity

For an orbit starting in the open quadrant the polynomial remainders
on the two axes have a common bound on each finite time interval.
Both coordinates have an exponential lower estimate with this bound.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace ClassicalChart

open Charts

variable {a : Data} {f g : Field} {L : Charts.Change} {w : Point} {s : ℝ}

theorem strict_chart (ha : Family a) :
    0 < a.k*(1-a.k) ∧ 0 < lin a ∧ 0 < quad a ∧ 0 < a.d := by
  refine ⟨mul_pos ha.k_bounds.1 (sub_pos.mpr ha.k_bounds.2),?_,?_,ha.parameters.2⟩
  · rcases ha with rfl | ⟨u,v,hu,hv,rfl⟩
    · exact lt_trans (by norm_num) song_kinetic_bounds.1
    · exact lt_of_lt_of_le (by norm_num) (chen_kinetic_bounds hu hv).1
  · rcases ha with rfl | ⟨u,v,hu,hv,rfl⟩
    · exact lt_trans (by norm_num) song_kinetic_bounds.2
    · exact lt_of_lt_of_le (by norm_num) (chen_kinetic_bounds hu hv).2

private theorem lower {u d : ℝ → ℝ} {t L : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s, HasDerivAt u (d s) s)
    (hl : ∀ s ∈ Icc 0 t, -L*u s ≤ d s) :
    u 0 * Real.exp (-L*t) ≤ u t := by
  have hm := exponential_bound (L := L) ht hd (fun s hs => by
    linarith only [hl s (Ioo_subset_Icc_self hs)])
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  simpa using hm

theorem face_estimate {γ : ℝ → Point} {T B : ℝ} (hf : Faces f)
    (h : PeriodicSolution f γ T) (hb : 0 ≤ B) (h₀ : Positive (γ 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 B,
      -L*(γ t).1 ≤ (f.eval (γ t)).1 ∧ -L*(γ t).2 ≤ (f.eval (γ t)).2 ∧
      (γ 0).1*Real.exp (-L*t) ≤ (γ t).1 ∧ (γ 0).2*Real.exp (-L*t) ≤ (γ t).2 := by
  let a := fun t => f.P.x + f.P.xx*(γ t).1 + f.P.xy*(γ t).2
  let b := fun t => f.Q.y + f.Q.xy*(γ t).1 + f.Q.yy*(γ t).2
  have hc := h.continuous
  have hk : Continuous (fun t => max |a t| |b t|) := by unfold a b; fun_prop
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B)).exists_bound_of_continuousOn
    hk.continuousOn
  have hh (t) (ht : t ∈ Icc 0 B) : |a t| ≤ L ∧ |b t| ≤ L :=
    max_le_iff.mp (le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hL t ht))
  have hd (t) (ht : t ∈ Icc 0 B) :
      -L*(γ t).1 ≤ (f.eval (γ t)).1 ∧ -L*(γ t).2 ≤ (f.eval (γ t)).2 := by
    have hp := positive_on_segment hf h h₀ ht.1
    have hx := mul_le_mul_of_nonneg_right (abs_le.mp (hh t ht).1).1 hp.1.le
    have hy := mul_le_mul_of_nonneg_right (abs_le.mp (hh t ht).2).1 hp.2.le
    have hpx := hf.1 _ hp.2.le
    have hpy := hf.2 _ hp.1.le
    simp only [Field.eval,Quad.eval,a,b] at hx hy hpx hpy ⊢
    constructor <;> linarith
  refine ⟨L,(abs_nonneg _).trans (hh 0 (left_mem_Icc.mpr hb)).1,?_⟩
  intro t ht
  refine ⟨(hd t ht).1,(hd t ht).2,?_,?_⟩
  · exact lower ht.1 (fun r => Examples.vel_fst (h.2.2.1 r))
      (fun r hr => (hd r (Icc_subset_Icc_right ht.2 hr)).1)
  · exact lower ht.1 (fun r => Examples.vel_snd (h.2.2.1 r))
      (fun r hr => (hd r (Icc_subset_Icc_right ht.2 hr)).2)

end ClassicalChart

end Coverage
end PositiveCycles
