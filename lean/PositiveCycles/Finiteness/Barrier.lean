/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Gap
import PositiveCycles.Crossings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Barrier estimates for a pair of oscillator branches -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Escape
open Real Set Filter Topology Turns

def Above (φ : ℝ → ℝ) (W r : ℝ) : Prop :=
  ∀ w ≥ W, (1+r^2)*w < φ (r*w)

def Below (φ : ℝ → ℝ) (W r d : ℝ) : Prop :=
  ∀ w ≥ W, ∀ s, 0 ≤ s → s ≤ r*w → φ s*w + d*w^2 ≤ w^2+s^2

variable {φ ψ u U v V : ℝ → ℝ} {W L N ρ σ a b k δ r d : ℝ}

theorem Side.cap (h : Side φ W L u) (hW : 0 < W) (hr : 0 < r)
    (hi : Above φ W r) {t : ℝ} (ht : t ∈ Icc W L) :
    u t ≤ r*t := by
  let F (w : ℝ) := half u w - r^2/2*w^2
  have hc : ContinuousOn F (Icc W L) :=
    ((h.cont.pow 2).div_const 2).sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have he : F L < 0 := by
    have hp := hW.trans_le (ht.1.trans ht.2)
    apply sub_neg.mpr
    rw [half,h.tip]
    norm_num
    positivity
  by_contra! hn
  have hp := hW.trans_le ht.1
  have hm : 0 < F t := by
    unfold F half
    linarith only [(sq_lt_sq₀ (mul_pos hr hp).le (h.nonneg _ ht)).mpr hn]
  have hk : IsCompact (Icc t L ∩ {w | F w ≤ 0}) :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le (hc.mono (Icc_subset_Icc ht.1 le_rfl)) continuousOn_const)
      (fun _ hw => hw.1)
  obtain ⟨w,⟨hw,hw'⟩,hle⟩ := hk.exists_isLeast ⟨L,right_mem_Icc.mpr ht.2,he.le⟩
  change F w ≤ 0 at hw'
  have hx : t < w := hw.1.lt_of_ne (by rintro rfl; exact hm.not_ge hw')
  have before {s : ℝ} (hs : s ∈ Ioo t w) : 0 < F s :=
    lt_of_not_ge fun hle' => hs.2.not_ge (hle ⟨⟨hs.1.le,hs.2.le.trans hw.2⟩,hle'⟩)
  have hz : F w = 0 := by
    apply hw'.eq_or_lt.resolve_right
    intro hneg
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Ioo' hx.le
      (hc.mono (Icc_subset_Icc ht.1 hw.2)) ⟨hneg,hm⟩
    exact (before hs).ne' hs'
  have hh : w ∈ Ioo W L :=
    ⟨ht.1.trans_lt hx, hw.2.lt_of_ne (by rintro rfl; exact he.ne hz)⟩
  have hu : u w = r*w := by
    apply (sq_eq_sq₀ (h.nonneg _ (Ioo_subset_Icc_self hh)) (mul_pos hr (hp.trans hx)).le).mp
    unfold F half at hz
    linarith only [hz]
  have hF : HasDerivAt F (φ (u w)-w-r^2*w) w := by
    convert! (h.slope w hh).sub (((hasDerivAt_id' w).pow 2).const_mul (r^2/2)) using 1
    norm_num
    ring
  have hpos : 0 < φ (u w)-w-r^2*w := by rw [hu]; linarith only [hi w hh.1.le]
  obtain ⟨s,hs,hss⟩ := ((Slices.up_of_pos hF hz hpos).1.and (Ioo_mem_nhdsLT hx)).exists
  exact hs.not_ge (before hss).le

theorem Side.floor (h : Side φ W L u) (hW : 0 < W) (hr : 0 < r)
    (hd : 0 < d) (hδ : 0 < δ) (hs : r^2/2 ≤ -d*log δ)
    (hi : Below φ W r d) {t : ℝ} (ht : t ∈ Icc W (δ*L)) (htL : t ≤ L) :
    r*t ≤ u t := by
  have hp := hW.trans_le ht.1
  have hL := hp.trans_le htL
  let B (w : ℝ) := r^2/2 - d*(log w-log t)
  let F (w : ℝ) := half u w - w^2*B w
  have hc : ContinuousOn F (Icc t L) := by
    have hl : ContinuousOn log (Icc t L) :=
      fun _ hw => (continuousAt_log (hp.trans_le hw.1).ne').continuousWithinAt
    have hb : ContinuousOn B (Icc t L) :=
      continuousOn_const.sub (continuousOn_const.mul (hl.sub continuousOn_const))
    exact (((h.cont.mono (Icc_subset_Icc ht.1 le_rfl)).pow 2).div_const 2).sub
      ((continuousOn_id.pow 2).mul hb)
  have he : 0 ≤ F L := by
    have hh := log_le_log hp ht.2
    rw [log_mul hδ.ne' hL.ne'] at hh
    have hneg : B L ≤ 0 := by
      unfold B
      linarith only [hs,mul_le_mul_of_nonneg_left hh hd.le]
    apply sub_nonneg.mpr
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg).trans
      (div_nonneg (sq_nonneg _) (by norm_num))
  have ha : 0 ≤ F t := by
    apply Turns.backward_barrier hc he _ (left_mem_Icc.mpr htL)
    intro w hw hn
    have hw' : w ∈ Ioo W L := ⟨ht.1.trans_lt hw.1,hw.2⟩
    have hw₀ := hp.trans hw.1
    have hu := h.nonneg _ (Ioo_subset_Icc_self hw')
    have hub : u w ≤ r*w := by
      have hh : B w ≤ r^2/2 :=
        sub_le_self _ (mul_nonneg hd.le (sub_nonneg.mpr (log_le_log hp hw.1.le)))
      apply (sq_le_sq₀ hu (mul_pos hr hw₀).le).mp
      unfold F half at hn
      linarith only [hn,mul_le_mul_of_nonneg_left hh (sq_nonneg w)]
    have hb : HasDerivAt B (-(d/w)) w := by
      convert! ((((hasDerivAt_log hw₀.ne').sub_const (log t)).const_mul d).const_sub
        (r^2/2)) using 1
    have hh : HasDerivAt F (φ (u w) - w - (2*w*B w - w*d)) w := by
      convert! (h.slope w hw').sub (((hasDerivAt_id' w).pow 2).mul hb) using 1
      norm_num
      field_simp
      ring
    refine ⟨_,?_,hh⟩
    apply nonpos_of_mul_nonpos_right _ hw₀
    unfold F half at hn
    linarith only [hn,hi w hw'.1.le _ hu hub]
  apply (sq_le_sq₀ (mul_pos hr hp).le (h.nonneg _ ⟨ht.1,htL⟩)).mp
  simp only [F,half,B,sub_self,mul_zero,sub_zero] at ha
  linarith only [ha]

theorem separated_tops (c : Rates φ ψ W ρ σ a b k)
    (hd : 0 < d) (hδ : 0 < δ) (hs : ρ^2/2 ≤ -d*log δ)
    (fa : Above φ W ρ) (fb : Below φ W σ d) (gb : Below ψ W ρ d)
    (C : ℝ) :
    ∃ M : ℝ, ∀ L N : ℝ, M < L → L ≤ δ*N →
      ∀ u U v V, Pair φ W L N u U → Pair ψ W L N v V →
        log (gap U u W) - log (gap V v W) < C := by
  have hlt : δ < 1 := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Real.log_nonneg h)
    linarith only [hs,hh,sq_pos_of_pos c.rho]
  let R := ((2-k)*log δ-C)/(a-b) + log W
  refine ⟨max W (exp R)/δ,?_⟩
  intro L N hL hN u U v V f g
  have ht := (div_lt_iff₀ hδ).mp hL
  rw [mul_comm L] at ht
  obtain ⟨hw,hr⟩ := max_lt_iff.mp ht
  have hT := c.pos.trans hw
  have hp := pos_of_mul_pos_right hT hδ.le
  have hu := mul_lt_of_lt_one_left hp hlt
  have hb := (div_lt_iff₀ (sub_pos.mpr c.high)).mp
    (show ((2-k)*log δ-C)/(a-b) < log (δ*L)-log W from
      lt_sub_iff_add_lt.mpr ((log_exp R).symm.trans_lt (log_lt_log (exp_pos R) hr)))
  have hσ : σ^2/2 ≤ -d*log δ :=
    (div_le_div_of_nonneg_right ((sq_le_sq₀ c.small.le c.rho.le).mpr c.order)
      (by norm_num : (0:ℝ) ≤ 2)).trans hs
  refine (gap_estimate c f g hδ hw hu ?_ ?_ ?_ ?_).trans_lt ?_
  · exact fun _ ht' => f.inner.floor c.pos c.small hd hδ hσ fb ht' (ht'.2.trans hu.le)
  · exact fun _ ht' => f.outer.cap c.pos c.rho fa ⟨ht'.1,ht'.2.trans (hu.trans f.tops).le⟩
  · exact fun _ ht' => g.inner.floor c.pos c.rho hd hδ hs gb ht' (ht'.2.trans hu.le)
  · exact fun _ ht' => g.outer.floor c.pos c.rho hd hδ hs gb
      ⟨hw.le.trans ht'.1,ht'.2.trans hN⟩ (ht'.2.trans g.tops.le)
  · linarith only [hb]

end PositiveCycles.Escape
