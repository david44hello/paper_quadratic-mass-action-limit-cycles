/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Comparison
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Secant bounds for the two radii of a nested pair of ovals -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Escape
open Set Real Turns

/-- The radius on one side of the oval. Its square is differentiable
away from the tip even where the radial coordinate is inconvenient. -/
structure Side (φ : ℝ → ℝ) (W L : ℝ) (u : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc W L)
  nonneg : ∀ w ∈ Icc W L, 0 ≤ u w
  tip : u L = 0
  slope : ∀ w ∈ Ioo W L, HasDerivAt (half u) (φ (u w) - w) w

/-- A nested pair cut off at a common height W, with the inner tip at L. -/
structure Pair (φ : ℝ → ℝ) (W L N : ℝ) (u U : ℝ → ℝ) : Prop where
  inner : Side φ W L u
  outer : Side φ W N U
  tops : L < N
  order : ∀ w ∈ Icc W L, u w < U w

/-- Uniform secant estimates on the two branches. The positive constants
a and b include the division by ρ in the logarithmic derivative. -/
structure Rates (φ ψ : ℝ → ℝ) (W ρ σ a b k : ℝ) : Prop where
  pos : 0 < W
  rho : 0 < ρ
  small : 0 < σ
  order : σ ≤ ρ
  high : b < a
  low : 0 < b
  bound : 0 < k
  fast : ∀ x y, σ*W ≤ x → x ≤ y → a*ρ*(y-x) ≤ φ y - φ x
  slow : ∀ x y, σ*W ≤ x → x ≤ y → ψ y - ψ x ≤ b*ρ*(y-x)
  lip : ∀ x y, 0 ≤ x → x ≤ y → 2*(ψ y - ψ x) ≤ k*ρ*(y-x)

variable {φ ψ u U v V : ℝ → ℝ} {W L N ρ σ a b k δ : ℝ}

namespace Pair

variable (d : Pair φ W L N u U) {w x y : ℝ}
include d

theorem positive (hw : w ∈ Icc W L) : 0 < gap U u w := by
  have hn := d.inner.nonneg _ hw
  have hp := d.order _ hw
  have he := mul_pos (sub_pos.mpr hp) (add_pos_of_pos_of_nonneg (hn.trans_lt hp) hn)
  unfold gap half
  linarith only [he]

theorem continuous : ContinuousOn (fun t => log (gap U u t)) (Icc W L) := by
  have hc := d.outer.cont.mono (Icc_subset_Icc_right d.tops.le)
  exact (((hc.pow 2).div_const 2).sub ((d.inner.cont.pow 2).div_const 2)).log
    (fun t ht => (d.positive ht).ne')

theorem derivative (hw : w ∈ Ioo W L) :
    HasDerivAt (fun t => log (gap U u t)) ((φ (U w)-φ (u w))/gap U u w) w := by
  have he := (d.outer.slope w ⟨hw.1,hw.2.trans d.tops⟩).sub (d.inner.slope w hw)
  rw [sub_sub_sub_cancel_right] at he
  exact he.log (d.positive (Ioo_subset_Icc_self hw)).ne'

theorem lower (hW : 0 < W) (hxy : x ≤ y) (hx : W ≤ x) (hy : y ≤ L)
    (hs : ∀ t ∈ Ioo x y, a * gap U u t ≤ (φ (U t)-φ (u t))*t) :
    a*(log y-log x) ≤ log (gap U u y) - log (gap U u x) := by
  have hc := d.continuous.mono (Icc_subset_Icc hx hy)
  have hl : ContinuousOn log (Icc x y) :=
    fun t ht => (continuousAt_log ((hW.trans_le hx).trans_le ht.1).ne').continuousWithinAt
  have h : MonotoneOn (fun t => log (gap U u t)-a*log t) (Icc x y) := by
    apply Turns.inc (hc.sub (continuousOn_const.mul hl))
    intro t ht
    have hm : t ∈ Ioo W L := ⟨hx.trans_lt ht.1,ht.2.trans_le hy⟩
    have hp := hW.trans hm.1
    refine ⟨_,sub_nonneg.mpr ?_,(d.derivative hm).sub ((hasDerivAt_log hp.ne').const_mul a)⟩
    rw [← div_eq_mul_inv,div_le_div_iff₀ hp (d.positive (Ioo_subset_Icc_self hm))]
    exact hs t ht
  have hi := h (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  linarith only [hi]

theorem upper (hW : 0 < W) (hxy : x ≤ y) (hx : W ≤ x) (hy : y ≤ L)
    (hs : ∀ t ∈ Ioo x y, (φ (U t)-φ (u t))*t ≤ a * gap U u t) :
    log (gap U u y) - log (gap U u x) ≤ a*(log y-log x) := by
  have hc := d.continuous.mono (Icc_subset_Icc hx hy)
  have hl : ContinuousOn log (Icc x y) :=
    fun t ht => (continuousAt_log ((hW.trans_le hx).trans_le ht.1).ne').continuousWithinAt
  have h : AntitoneOn (fun t => log (gap U u t)-a*log t) (Icc x y) := by
    apply Turns.dec (hc.sub (continuousOn_const.mul hl))
    intro t ht
    have hm : t ∈ Ioo W L := ⟨hx.trans_lt ht.1,ht.2.trans_le hy⟩
    have hp := hW.trans hm.1
    refine ⟨_,sub_nonpos.mpr ?_,(d.derivative hm).sub ((hasDerivAt_log hp.ne').const_mul a)⟩
    rw [← div_eq_mul_inv,div_le_div_iff₀ (d.positive (Ioo_subset_Icc_self hm)) hp]
    exact hs t ht
  have hi := h (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  linarith only [hi]

end Pair

namespace Rates

variable (c : Rates φ ψ W ρ σ a b k) {w : ℝ}
include c

theorem large_gap (f : Pair φ W L N u U) (hw : w ∈ Icc W L)
    (hu : σ*w ≤ u w) (hU : U w ≤ ρ*w) :
    a * gap U u w ≤ (φ (U w)-φ (u w))*w := by
  have ho := f.order w hw
  have h₁ := c.fast _ _ ((mul_le_mul_of_nonneg_left hw.1 c.small.le).trans hu) ho.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (c.pos.trans_le hw.1).le
  have h₃ : U w + u w ≤ 2*ρ*w := by linarith only [hU,ho]
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (c.low.trans c.high).le (sub_nonneg.mpr ho.le))
  unfold gap half
  linarith only [h₂,h₄]

theorem small_gap (g : Pair ψ W L N v V) (hw : w ∈ Icc W L)
    (hv : ρ*w ≤ v w) :
    (ψ (V w)-ψ (v w))*w ≤ b * gap V v w := by
  have ho := g.order w hw
  have h₁ := c.slow _ _ ((mul_le_mul c.order hw.1 c.pos.le c.rho.le).trans hv) ho.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (c.pos.trans_le hw.1).le
  have h₃ : 2*ρ*w ≤ V w + v w := by linarith only [hv,ho]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg c.low.le (sub_nonneg.mpr ho.le))
  unfold gap half
  linarith only [h₂,h₄]

theorem near_tip (g : Pair ψ W L N v V) (hw : w ∈ Icc W L)
    (hV : ρ*w ≤ V w) :
    (ψ (V w)-ψ (v w))*w ≤ k * gap V v w := by
  have ho := g.order w hw
  have h₀ := g.inner.nonneg w hw
  have h₁ := c.lip _ _ h₀ ho.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (c.pos.trans_le hw.1).le
  have h₃ := mul_le_mul_of_nonneg_right (hV.trans (le_add_of_nonneg_right h₀))
    (mul_nonneg c.bound.le (sub_nonneg.mpr ho.le))
  unfold gap half
  linarith only [h₂,h₃]

end Rates

theorem gap_estimate (c : Rates φ ψ W ρ σ a b k)
    (f : Pair φ W L N u U) (g : Pair ψ W L N v V)
    (hδ : 0 < δ) (hs : W < δ*L) (ht : δ*L < L)
    (hu : ∀ w ∈ Icc W (δ*L), σ*w ≤ u w)
    (hU : ∀ w ∈ Icc W (δ*L), U w ≤ ρ*w)
    (hv : ∀ w ∈ Icc W (δ*L), ρ*w ≤ v w)
    (hV : ∀ w ∈ Icc (δ*L) L, ρ*w ≤ V w) :
    log (gap U u W) - log (gap V v W) ≤
      (2-k)*log δ - (a-b)*(log (δ*L) - log W) := by
  have hL := (c.pos.trans hs).trans ht
  have h₁ : a*(log (δ*L)-log W) ≤ log (gap U u (δ*L)) - log (gap U u W) := by
    apply f.lower c.pos hs.le le_rfl ht.le
    intro t h
    exact c.large_gap f ⟨h.1.le,(h.2.trans ht).le⟩
      (hu _ (Ioo_subset_Icc_self h)) (hU _ (Ioo_subset_Icc_self h))
  have h₂ : log (gap V v (δ*L)) - log (gap V v W) ≤ b*(log (δ*L)-log W) := by
    apply g.upper c.pos hs.le le_rfl ht.le
    intro t h
    exact c.small_gap g ⟨h.1.le,(h.2.trans ht).le⟩ (hv _ (Ioo_subset_Icc_self h))
  have h₃ : log (gap V v L) - log (gap V v (δ*L)) ≤ k*(log L-log (δ*L)) := by
    apply g.upper c.pos ht.le hs.le le_rfl
    intro t h
    exact c.near_tip g ⟨(hs.trans h.1).le,h.2.le⟩ (hV _ (Ioo_subset_Icc_self h))
  have h₄ : gap U u (δ*L) ≤ δ^2*gap V v L := by
    have hz := f.outer.nonneg (δ*L) ⟨hs.le,(ht.trans f.tops).le⟩
    have hd := hU _ (right_mem_Icc.mpr hs.le)
    have he := hV _ (right_mem_Icc.mpr ht.le)
    have hsq := pow_le_pow_left₀ hz
      (hd.trans (show ρ*(δ*L) ≤ δ*V L by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left he hδ.le)) 2
    unfold gap half
    rw [g.inner.tip]
    linarith only [hsq,sq_nonneg (u (δ*L))]
  have h₅ := Real.log_le_log (f.positive ⟨hs.le,ht.le⟩) h₄
  rw [Real.log_mul (pow_ne_zero 2 hδ.ne') (g.positive (right_mem_Icc.mpr (hs.trans ht).le)).ne',
    Real.log_pow,Nat.cast_ofNat] at h₅
  rw [Real.log_mul hδ.ne' hL.ne'] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,h₅]

end PositiveCycles.Escape
