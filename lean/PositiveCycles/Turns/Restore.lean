/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Solve
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The solution stays above the cutoff -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

variable {E : ℝ → ℝ}

theorem restored (d : Strip k T M) (hs : s = 1 ∨ s = -1) (hm : m ≤ M)
    (hc : ContinuousOn E (Icc T m)) (he : E m = 0)
    (hd : ∀ x ∈ Ioo T m, HasDerivAt E (s*speed d.c (√(m-x)) (E x)-k x) x)
    (ht : t ∈ Icc T m) : (d.c*√(m-t))^2 ≤ 2*E t := by
  let F (x : ℝ) := E x - d.c^2/2*(m-x)
  have hF : ContinuousOn F (Icc T m) := hc.sub (by fun_prop)
  have ha : 0 ≤ F t := by
    apply backward_barrier hF (by simp [F,he]) _ ht
    intro x hx hn
    have hr := sub_pos.mpr hx.2
    have hmax : 2*E x ≤ (d.c*√(m-x))^2 := by
      rw [mul_pow,sq_sqrt hr.le]
      unfold F at hn
      linarith
    have hp : 0 ≤ d.c*√(m-x) := mul_nonneg d.small.le (sqrt_nonneg _)
    have hw : speed d.c (√(m-x)) (E x) = d.c*√(m-x) := by
      rw [speed,max_eq_right hmax,sqrt_sq hp]
    have hv : s*speed d.c (√(m-x)) (E x) ≤ d.c*√(M-T) := by
      rw [hw]
      apply le_trans _ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub hm hx.1.le)) d.small.le)
      rcases hs with h|h <;> rw [h] <;> linarith
    refine ⟨_,?_,(hd x hx).sub (((hasDerivAt_id' x).const_sub m).const_mul (d.c^2/2))⟩
    linarith only [hv,d.low x ⟨hx.1.le,hx.2.le.trans hm⟩]
  unfold F at ha
  rw [mul_pow,sq_sqrt (sub_nonneg.mpr ht.2)]
  linarith

theorem exist_wing (d : Strip k T M) (hs : s = 1 ∨ s = -1)
    (h : T < m) (hm : m ≤ M) : ∃ u, Wing s k T m u := by
  obtain ⟨G,hg,hc,hd⟩ := solve d hs h hm
  let r (t : ℝ) := √(m-t)
  let F := G ∘ r
  have hF : ContinuousOn F (Icc T m) :=
    hc.comp (by unfold r; fun_prop)
      (fun t ht => ⟨sqrt_nonneg _,sqrt_le_sqrt (sub_le_sub le_rfl ht.1)⟩)
  have he : F m = 0 := by simp [F,r,hg]
  have hD (x : ℝ) (hx : x ∈ Ioo T m) :
      HasDerivAt F (s*speed d.c (√(m-x)) (F x)-k x) x := by
    have hp := sub_pos.mpr hx.2
    have hv : r x ∈ Ioo 0 (√(m-T)) :=
      ⟨sqrt_pos.mpr hp,sqrt_lt_sqrt hp.le (sub_lt_sub_left hx.1 m)⟩
    have hr : HasDerivAt r (-1/(2*r x)) x :=
      ((hasDerivAt_id' x).const_sub m).sqrt hp.ne'
    convert (hd _ hv).comp x hr using 1
    have hh : m-(r x)^2 = x := by rw [show r x^2 = m-x from sq_sqrt hp.le]; ring
    change s*speed d.c (r x) (G (r x))-k x = _
    rw [rhs,hh]
    have hn := hv.1
    field_simp
    ring
  let w (x : ℝ) := √(2*F x)
  have hb := fun t ht => restored d hs hm hF he hD (t := t) ht
  have heq (x) (hx : x ∈ Icc T m) : half w x = F x := by
    rw [half,show w x ^ 2 = 2*F x from sq_sqrt ((sq_nonneg _).trans (hb x hx))]
    ring
  refine ⟨w,hs,h,?_,?_,by simp [w,he],?_⟩
  · exact (continuousOn_const.mul hF).sqrt
  · intro x hx
    exact sqrt_pos.mpr ((sq_pos_of_pos (mul_pos d.small
      (sqrt_pos.mpr (sub_pos.mpr hx.2)))).trans_le (hb x (Ico_subset_Icc_self hx)))
  · intro x hx
    have hh := hD x hx
    rw [speed,max_eq_left (hb x (Ioo_subset_Icc_self hx))] at hh
    exact hh.congr_of_eventuallyEq (eventually_of_mem (Icc_mem_nhds hx.1 hx.2) heq)

end Turns
end PositiveCycles
