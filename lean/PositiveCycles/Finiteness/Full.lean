/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Compact sections in nested Liénard ovals -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Escape
open Real Set Filter Topology Turns

structure Full (φ : ℝ → ℝ) (h L : ℝ) (u : ℝ → ℝ) : Prop extends Side φ (-h) L u where
  top : 0 < L
  bottom : 0 < h
  start : u (-h) = 0
  pos : ∀ t ∈ Ioo (-h) L, 0 < u t

/-- One side of an ordered collection of closed ovals, indexed by upper
height. The lower heights and the other side have the same index. -/
structure Stack (φ : ℝ → ℝ) (S : Set ℝ) (b : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  full : ∀ L ∈ S, Full φ (b L) L (u L)
  nested : ∀ L ∈ S, ∀ N ∈ S, L < N →
    b L < b N ∧ ∀ w ∈ Icc (-(b L)) L, u L w < u N w

variable {φ ψ : ℝ → ℝ} {p q : ℝ} {S : Set ℝ}
    {b : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- A single constant controls both secant signs on the whole ray. -/
structure Lips (φ : ℝ → ℝ) (K : ℝ) : Prop where
  zero : φ 0 = 0
  pos : 0 < K
  bound : ∀ x y, 0 ≤ x → x ≤ y → |φ y-φ x| ≤ K*(y-x)

theorem Slope.lips (f : Slope φ p) : ∃ K, Lips φ K := by
  obtain ⟨J,hJ,hj⟩ := f.lip
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((f.limit.eventually
    (lt_mem_nhds (sub_lt_self p (show (0:ℝ) < 1 by norm_num)))).and
    (eventually_ge_atTop (0:ℝ)))
  have hn := (hT T le_rfl).2
  obtain ⟨m,_,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hn)
    (f.cont.mono (show Icc 0 T ⊆ Ici 0 from fun _ ht => ht.1))
  obtain ⟨K,hK⟩ := exists_gt (max J (max (-(deriv φ m)) (1-p)))
  simp only [max_lt_iff] at hK
  obtain ⟨hk,h₁,h₂⟩ := hK
  have hd (x : ℝ) (hx : 0 ≤ x) : -K ≤ deriv φ x := by
    rcases le_total x T with h|h
    · exact le_trans (by linarith only [h₁]) (show deriv φ m ≤ deriv φ x from hm ⟨hx,h⟩)
    have hw := (hT x h).1
    linarith only [hw,h₂]
  refine ⟨K,f.zero,hJ.trans hk,fun x y hx hy => abs_le.mpr ⟨?_,?_⟩⟩
  · rw [← neg_mul]
    exact f.lower hd le_rfl hx hy
  exact (hj x hx y hy).trans (mul_le_mul_of_nonneg_right hk.le (sub_nonneg.mpr hy))

variable {x X : ℝ → ℝ} {h H L N K t W α : ℝ}

theorem Lips.at_point (c : Lips φ K) {y : ℝ} (hy : 0 ≤ y) : |φ y| ≤ K*y := by
  simpa [c.zero] using c.bound 0 y le_rfl hy

namespace Full

variable (f : Full φ h L x)
include f

theorem part (hw : -h ≤ W) : Side φ W L x :=
  ⟨f.cont.mono (Icc_subset_Icc_left hw),fun _ ht => f.nonneg _ ⟨hw.trans ht.1,ht.2⟩,
    f.tip,fun _ ht => f.slope _ ⟨hw.trans_lt ht.1,ht.2⟩⟩

theorem dx (ht : t ∈ Ioo (-h) L) :
    HasDerivAt x ((φ (x t)-t)/x t) t := by
  have hp := f.pos _ ht
  have he : HasDerivAt (fun w => (x w)^2) (2*(φ (x t)-t)) t := by
    have hh : (fun w => (x w)^2) = fun w => 2*half x w := by
      funext w
      unfold half
      ring
    rw [hh]
    exact (f.slope _ ht).const_mul 2
  have hd := he.sqrt (sq_pos_of_pos hp).ne'
  rw [sqrt_sq hp.le, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with w hw
  exact (sqrt_sq (f.pos w hw).le).symm

theorem ch : ContinuousOn (half x) (Icc (-h) L) := (f.cont.pow 2).div_const _

theorem zero : half x (-h) = 0 := by simp [half,f.start]

/-- A uniform linear upper bound measured from the lower endpoint. -/
theorem ceiling (c : Lips φ K) (hh : h ≤ H)
    (ht : t ∈ Icc (-h) L) (ht' : t ≤ W) :
    half x t ≤ ((H+K)*exp (K*H)*exp (K*W))*(t+h) := by
  have hk := c.pos
  have hpos := f.bottom.trans_le hh
  let D := (H+K)*exp (K*H)
  let E (w : ℝ) := exp (-K*w)
  have hm : AntitoneOn (fun w => half x w * E w - D*w) (Icc (-h) L) := by
    have he : Continuous E := by unfold E; fun_prop
    apply Turns.dec ((f.ch.mul he.continuousOn).sub (continuousOn_const.mul continuousOn_id))
    intro w hw
    have hd : HasDerivAt E (E w * (-K)) w := by
      simpa [E] using ((hasDerivAt_id' w).const_mul (-K)).exp
    refine ⟨_,?_,((f.slope _ hw).mul hd).sub ((hasDerivAt_id' w).const_mul D)⟩
    have hx := (abs_le.mp (c.at_point (f.nonneg w (Ioo_subset_Icc_self hw)))).2
    have hsq : x w ≤ 1 + half x w := by unfold half; linarith only [sq_nonneg (x w-1)]
    have h₁ : φ (x w)-w-K*half x w ≤ H+K := by
      linarith only [hw.1,hh,hx,mul_le_mul_of_nonneg_left hsq hk.le]
    have h₂ : E w ≤ exp (K*H) := by
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (show -w ≤ H by linarith only [hw.1,hh]) hk.le]
    unfold D
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ E w from (exp_pos _).le),
      mul_le_mul_of_nonneg_left h₂ (add_pos hpos hk).le]
  have he := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [f.zero,zero_mul] at he
  have h₁ : half x t*E t ≤ D*(t+h) := by linarith only [he]
  have h₂ : half x t ≤ D*(t+h)*exp (K*t) := by
    have he' := mul_le_mul_of_nonneg_right h₁ (exp_pos (K*t)).le
    rwa [mul_assoc (half x t),show E t*exp (K*t) = 1 by
      dsimp only [E]; rw [neg_mul,exp_neg,inv_mul_cancel₀ (exp_pos _).ne'],mul_one] at he'
  have h₃ : 0 ≤ D*(t+h) :=
    mul_nonneg (mul_pos (add_pos hpos hk) (exp_pos _)).le (by linarith only [ht.1])
  refine h₂.trans ?_
  change D*(t+h)*exp (K*t) ≤ D*exp (K*W)*(t+h)
  rw [mul_right_comm D (exp (K*W))]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' hk.le)) h₃

theorem base (c : Lips φ K) (hh : h ≤ H) (ha : 0 < α)
    (ht : t ∈ Icc (-h) L) (ht' : t ≤ -α) :
    (α/2*exp (-(K^2/α)*H))*(t+h) ≤ half x t := by
  let J := K^2/α
  have hj : 0 ≤ J := div_nonneg (sq_nonneg _) ha.le
  let D := α/2*exp (-J*H)
  let E (w : ℝ) := exp (J*w)
  have hm : MonotoneOn (fun w => half x w * E w - D*w) (Icc (-h) t) := by
    have he : Continuous E := by unfold E; fun_prop
    apply Turns.inc (((f.ch.mono (Icc_subset_Icc_right ht.2)).mul he.continuousOn).sub
      (continuousOn_const.mul continuousOn_id))
    intro w hw
    have hw' : w ∈ Ioo (-h) L := ⟨hw.1,hw.2.trans_le ht.2⟩
    have hd : HasDerivAt E (E w * J) w := by
      simpa [E] using ((hasDerivAt_id' w).const_mul J).exp
    refine ⟨_,?_,((f.slope _ hw').mul hd).sub ((hasDerivAt_id' w).const_mul D)⟩
    have hx := (abs_le.mp (c.at_point (f.nonneg w (Ioo_subset_Icc_self hw')))).1
    have hsq : K*x w ≤ α/2+J*half x w := by
      apply (mul_le_mul_iff_right₀ ha).mp
      have he' : α*J = K^2 := mul_div_cancel₀ _ ha.ne'
      unfold half
      linarith only [sq_nonneg (K*x w-α),congrArg (fun y => y*(x w)^2) he']
    have h₁ : α/2 ≤ φ (x w)-w+J*half x w := by linarith only [hsq,hx,hw.2,ht']
    have h₂ : exp (-J*H) ≤ E w := by
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (show -H ≤ w by linarith only [hh,hw.1]) hj]
    unfold D
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ E w from (exp_pos _).le),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ α/2 by linarith)]
  have he := hm (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  simp only [f.zero,zero_mul] at he
  have he' : D*(t+h) ≤ half x t * E t := by linarith only [he]
  have ht₀ : E t ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hj (ht'.trans (neg_nonpos.mpr ha.le)))
  exact he'.trans (mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (by norm_num)) ht₀)

end Full

end PositiveCycles.Escape
