/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Comparability at any fixed section above the center -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Escape
open Real Set Filter Topology Turns

variable {φ ψ : ℝ → ℝ} {p q : ℝ} {S : Set ℝ}
    {b : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {x X : ℝ → ℝ} {h j H L N K t W α m : ℝ}

theorem Stack.pair (hu : Stack φ S b u) (hl : L ∈ S) (hn : N ∈ S)
    (ho : L < N) : Pair φ (-(b L)) L N (u L) (u N) := by
  obtain ⟨hh,hx⟩ := hu.nested L hl N hn ho
  exact ⟨(hu.full L hl).toSide, (hu.full N hn).part (neg_le_neg hh.le), ho,hx⟩

theorem Stack.cut (hu : Stack φ S b u) (hl : L ∈ S) (hn : N ∈ S)
    (ho : L < N) (hw : 0 < W) : Pair φ W L N (u L) (u N) := by
  have hk := (neg_neg_of_pos (hu.full L hl).bottom).trans hw
  have hj := (neg_neg_of_pos (hu.full N hn).bottom).trans hw
  exact ⟨(hu.full L hl).part hk.le,(hu.full N hn).part hj.le,ho,
    fun t ht => (hu.pair hl hn ho).order _ ⟨hk.le.trans ht.1,ht.2⟩⟩

theorem Stack.minimum (hu : Stack φ S b u) {R : ℝ} (hR : R ∈ S) (ha : α < b R)
    (ha' : 0 < α) (hw : 0 < W) (hr : W < R) :
    ∃ m > (0:ℝ), ∀ L ∈ S, R < L → ∀ t ∈ Icc (-α) W, m ≤ u L t := by
  have hs : Icc (-α) W ⊆ Ioo (-(b R)) R :=
    fun _ ht => ⟨(neg_lt_neg ha).trans_le ht.1,ht.2.trans_lt hr⟩
  have hs' := hs.trans Ioo_subset_Icc_self
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ((neg_neg_of_pos ha').trans hw).le) ((hu.full R hR).cont.mono hs')
  exact ⟨u R t,(hu.full R hR).pos _ (hs ht),fun L hl ho w hw' =>
    le_trans (hm hw') ((hu.pair hR hl ho).order w (hs' hw')).le⟩

def upperC (H K W : ℝ) := (H+K)*exp (K*H)*exp (K*W)
def lowerC (α K H : ℝ) := α/2*exp (-(K^2/α)*H)
def spreadC (H α m K W : ℝ) :=
  (2*K/α)*((1+upperC H K W*(W+H)) + (K+(W+α)/m)*(W+H))

theorem spread (c : Lips φ K) (hw : 0 < W) (ha : 0 < α) (hm : 0 < m)
    (f : Full φ h L x) (d : Pair φ (-h) L N x X)
    (hl : W < L) (hh : h ≤ H) (hc : ∀ w ∈ Icc (-α) W, m ≤ x w) :
    |log (gap X x W) - log (gap X x (-h))| ≤ spreadC H α m K W := by
  have hk := c.pos
  have hp := f.bottom.trans_le hh
  have hu : 0 < upperC H K W := by unfold upperC; positivity
  have h₀ := f.ceiling c hh (show W ∈ Icc (-h) L from
    ⟨((neg_neg_of_pos f.bottom).trans hw).le,hl.le⟩) (le_refl W)
  have h₁ : x W ≤ 1+half x W := by unfold half; linarith only [sq_nonneg (x W-1)]
  have he : x W ≤ 1+upperC H K W*(W+H) := by
    have he' : half x W ≤ upperC H K W*(W+h) := h₀
    linarith only [h₁,he',mul_le_mul_of_nonneg_left hh hu.le]
  refine (change_bound c hw ha hm f d hl hc).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add he (mul_le_mul_of_nonneg_left
    (add_le_add_right hh W) (by positivity))) (by positivity)

theorem at_bottom (c : Lips φ K) (hw : 0 < W) (ha : 0 < α)
    (f : Full φ h L x) (g : Full φ j N X) (ha' : α ≤ h) (hj : h < j) (hh : j ≤ H) :
    log (gap X x (-h)) - log (j-h) ∈ Icc (log (lowerC α K H)) (log (upperC H K W)) := by
  have hk := c.pos
  have hp := g.bottom.trans_le hh
  have h₀ := neg_neg_of_pos f.bottom
  have hi : -h ∈ Icc (-j) N := ⟨(neg_lt_neg hj).le,(h₀.trans g.top).le⟩
  have hlow := g.base c hh ha hi (neg_le_neg ha')
  have hupp := g.ceiling c hh hi (h₀.trans hw).le
  rw [neg_add_eq_sub] at hlow hupp
  have hs := sub_pos.mpr hj
  have hc : 0 < lowerC α K H := by unfold lowerC; positivity
  have hd : 0 < upperC H K W := by unfold upperC; positivity
  have h₁ := log_le_log (mul_pos hc hs) hlow
  have h₂ := log_le_log ((mul_pos hc hs).trans_le hlow) hupp
  change log (lowerC α K H * (j-h)) ≤ _ at h₁
  change _ ≤ log (upperC H K W * (j-h)) at h₂
  rw [log_mul hc.ne' hs.ne'] at h₁
  rw [log_mul hd.ne' hs.ne'] at h₂
  rw [gap,f.zero,sub_zero]
  exact ⟨le_sub_iff_add_le.mpr h₁,sub_le_iff_le_add.mpr h₂⟩

theorem stack_gap (f : Slope φ p) (hu : Stack φ S b u)
    {W H R : ℝ} (hw : 0 < W) (hR : R ∈ S) (hr : W < R)
    (hH : ∀ L ∈ S, R < L → b L ≤ H) :
    ∃ A B : ℝ, ∀ L ∈ S, ∀ N ∈ S, R < L → L < N →
      log (gap (u N) (u L) W) - log (b N-b L) ∈ Icc A B := by
  obtain ⟨K,c⟩ := f.lips
  let a := b R/2
  have ha := half_pos (hu.full R hR).bottom
  have ha' := half_lt_self (hu.full R hR).bottom
  obtain ⟨m,hm,hmin⟩ := hu.minimum hR ha' ha hw hr
  refine ⟨log (lowerC a K H) - spreadC H a m K W,
    log (upperC H K W) + spreadC H a m K W,?_⟩
  intro L hl N hn ht ho
  have hd := hu.pair hl hn ho
  have hb := at_bottom c hw ha (hu.full L hl) (hu.full N hn)
    (ha'.trans (hu.nested R hR L hl ht).1).le (hu.nested L hl N hn ho).1
    (hH _ hn (ht.trans ho))
  have hs := abs_le.mp (spread c hw ha hm (hu.full L hl) hd (hr.trans ht)
    (hH _ hl ht) (hmin L hl ht))
  unfold a
  constructor
  · linarith only [hb.1,hs.1]
  linarith only [hb.2,hs.2]

end PositiveCycles.Escape
