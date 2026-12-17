/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Estimates using only smoothness on a ray and two limiting slopes -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Escape
open Real Set Filter Topology Turns

structure Slope (φ : ℝ → ℝ) (p : ℝ) : Prop where
  zero : φ 0 = 0
  diff : ∀ x ≥ 0, DifferentiableAt ℝ φ x
  cont : ContinuousOn (deriv φ) (Ici 0)
  limit : Tendsto (deriv φ) atTop (𝓝 p)

variable {φ ψ : ℝ → ℝ} {p q : ℝ}

namespace Slope

variable (f : Slope φ p) {T A x y : ℝ}
include f

theorem on_interval (hx : 0 ≤ x) : ContinuousOn φ (Icc x y) :=
  fun t ht => (f.diff t (hx.trans ht.1)).continuousAt.continuousWithinAt

theorem upper (hd : ∀ t ≥ T, deriv φ t ≤ A) (hz : 0 ≤ T) (hx : T ≤ x) (hy : x ≤ y) :
    φ y - φ x ≤ A*(y-x) := by
  have hm : AntitoneOn (fun t => φ t - A*t) (Icc x y) := by
    apply Turns.dec ((f.on_interval (hz.trans hx)).sub (continuousOn_const.mul continuousOn_id))
    intro t ht
    have h := hx.trans ht.1.le
    refine ⟨_,?_,(f.diff t (hz.trans h)).hasDerivAt.sub ((hasDerivAt_id' t).const_mul A)⟩
    rw [mul_one]
    exact sub_nonpos.mpr (hd t h)
  have hi := hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
  linarith only [hi]

theorem lower (hd : ∀ t ≥ T, A ≤ deriv φ t) (hz : 0 ≤ T) (hx : T ≤ x) (hy : x ≤ y) :
    A*(y-x) ≤ φ y - φ x := by
  have hm : MonotoneOn (fun t => φ t - A*t) (Icc x y) := by
    apply Turns.inc ((f.on_interval (hz.trans hx)).sub (continuousOn_const.mul continuousOn_id))
    intro t ht
    have h := hx.trans ht.1.le
    refine ⟨_,?_,(f.diff t (hz.trans h)).hasDerivAt.sub ((hasDerivAt_id' t).const_mul A)⟩
    rw [mul_one]
    exact sub_nonneg.mpr (hd t h)
  have hi := hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
  linarith only [hi]

theorem lip : ∃ K > (0:ℝ), ∀ x ≥ 0, ∀ y ≥ x, φ y - φ x ≤ K*(y-x) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((f.limit.eventually (gt_mem_nhds (lt_add_one p))).and (eventually_ge_atTop (0:ℝ)))
  have hn := (hT T le_rfl).2
  obtain ⟨m,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hn)
    (f.cont.mono (show Icc 0 T ⊆ Ici 0 from fun _ ht => ht.1))
  obtain ⟨K,hK⟩ := exists_gt (max 0 (max (deriv φ m) (p+1)))
  obtain ⟨hp,h₁,h₂⟩ := (max_lt_iff.mp hK).imp_right max_lt_iff.mp
  have hd (t : ℝ) (ht : 0 ≤ t) : deriv φ t ≤ K := by
    rcases le_total t T with h|h
    · exact (hm ⟨ht,h⟩).trans h₁.le
    exact ((hT t h).1.trans h₂).le
  exact ⟨K,hp,fun _ hx _ hy => f.upper hd le_rfl hx hy⟩

theorem majorant (hd : ∀ t ≥ T, deriv φ t ≤ A) (hz : 0 ≤ T) :
    ∃ C, ∀ x ≥ (0:ℝ), φ x ≤ A*x+C := by
  obtain ⟨m,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hz)
    ((f.on_interval (le_refl 0)).sub
      (continuousOn_const.mul continuousOn_id) :
      ContinuousOn (fun x => φ x-A*x) (Icc 0 T))
  refine ⟨φ m-A*m,fun x hx => ?_⟩
  rcases le_total x T with h|h
  · have he : φ x-A*x ≤ φ m-A*m := hm ⟨hx,h⟩
    linarith only [he]
  have he : φ T-A*T ≤ φ m-A*m := hm (right_mem_Icc.mpr hz)
  linarith only [he,f.upper hd hz le_rfl h]

end Slope

/-- A slope strictly between the limiting slopes, expressed as r + 1/r. -/
theorem choose_cut (hp : 2 < p) (hq : q < p) :
    ∃ ρ A B : ℝ, 0 < ρ ∧ ρ < 1 ∧ 2 < B ∧ q < B ∧ B < A ∧ A < p ∧
      B*ρ < 1+ρ^2 ∧ 1+ρ^2 < A*ρ := by
  obtain ⟨B,hB,hBp⟩ := exists_between (max_lt hp hq)
  obtain ⟨A,hA,hp'⟩ := exists_between hBp
  obtain ⟨m,h₁,h₂⟩ := exists_between hA
  obtain ⟨hb,hq'⟩ := max_lt_iff.mp hB
  have hc : Continuous (fun t : ℝ => 1+t^2-m*t) := by fun_prop
  have hz : (0:ℝ) ∈ Ioo (1+1^2-m*1) (1+0^2-m*0) := by
    constructor <;> linarith only [hb,h₁]
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo' (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn hz
  refine ⟨r,A,B,hr.1,hr.2,hb,hq',hA,hp',?_,?_⟩
  · linarith only [he,mul_lt_mul_of_pos_right h₁ hr.1]
  · linarith only [he,mul_lt_mul_of_pos_right h₂ hr.1]

variable {σ ρ d A B T W K C : ℝ}

theorem fast_floor (hW : 0 < W)
    (hK : ∀ x ≥ (0:ℝ), φ x ≤ K*x) (hk : 0 < K) (hσ : K*σ ≤ 1/2)
    (hd : d ≤ 1/2) : Below φ W σ d := by
  intro w hw x hx h
  have hp := hW.trans_le hw
  have hh := (hK x hx).trans (mul_le_mul_of_nonneg_left h hk.le)
  rw [← mul_assoc] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_right hσ hp.le)
  linarith only [mul_le_mul_of_nonneg_right he hp.le,
    mul_le_mul_of_nonneg_right hd (sq_nonneg w),sq_nonneg x]

theorem slow_floor (hW : 0 < W) (hr : ρ < 1) (hb : 2 < B)
    (hC : ∀ x ≥ (0:ℝ), ψ x ≤ B*x+C) (hd : 0 < d) (hsmall : C ≤ d*W)
    (hgap : 2*d ≤ 1+ρ^2-B*ρ) : Below ψ W ρ d := by
  intro w hw x hx h
  have hp := hW.trans_le hw
  have he := hsmall.trans (mul_le_mul_of_nonneg_left hw hd.le)
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ B-2*ρ by linarith only [hr,hb])
  have hi := mul_le_mul_of_nonneg_right hm hp.le
  have hc := mul_le_mul_of_nonneg_right ((hC _ hx).trans (add_le_add_right he _)) hp.le
  linarith only [hi,hc,sq_nonneg (x-ρ*w),mul_le_mul_of_nonneg_right hgap (sq_nonneg w)]

theorem fast_cap (f : Slope φ p) (ht : 0 ≤ T) (hr : 0 < ρ)
    (hT : T ≤ ρ*W) (hA : ∀ t ≥ T, A ≤ deriv φ t)
    (hg : 1+ρ^2 < A*ρ) (hc : A*T-φ T < (A*ρ-(1+ρ^2))*W) : Above φ W ρ := by
  intro w hw
  have hu := hT.trans (mul_le_mul_of_nonneg_left hw hr.le)
  have he := hc.trans_le (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hg.le))
  linarith only [f.lower hA ht le_rfl hu,he]

theorem controls (f : Slope φ p) (g : Slope ψ q) (hp : 2 < p) (hq : q < p) :
    ∃ W ρ σ a b k d, Rates φ ψ W ρ σ a b k ∧ 0 < d ∧
      Above φ W ρ ∧ Below φ W σ d ∧ Below ψ W ρ d := by
  obtain ⟨ρ,A,B,hr,hr',hb,hq',hba,hap,hb',ha'⟩ := choose_cut hp hq
  have hp' : 0 < B := by linarith only [hb]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (((eventually_ge_atTop (0:ℝ)).and
    (f.limit.eventually (lt_mem_nhds hap))).and (g.limit.eventually (gt_mem_nhds hq')))
  have ht := (hT T le_rfl).1.1
  have hA : ∀ t ≥ T, A ≤ deriv φ t := fun t h => (hT t h).1.2.le
  have hB : ∀ t ≥ T, deriv ψ t ≤ B := fun t h => (hT t h).2.le
  obtain ⟨C,hC⟩ := g.majorant hB ht
  obtain ⟨K,hK,hf⟩ := f.lip
  obtain ⟨J,hJ,hg⟩ := g.lip
  let σ := min ρ ((1/2)/K)
  let d := min (1/2) ((1+ρ^2-B*ρ)/2)
  have hσ : 0 < σ := lt_min hr (div_pos (by norm_num) hK)
  have hσ' : σ ≤ ρ := min_le_left _ _
  have hs : K*σ ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  have hd : 0 < d := lt_min (by norm_num) (div_pos (sub_pos.mpr hb') (by norm_num))
  have hd' : 2*d ≤ 1+ρ^2-B*ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp (min_le_right _ _)
  obtain ⟨W,hW⟩ := exists_gt (max 0 (max (T/σ)
    (max (C/d) ((A*T-φ T)/(A*ρ-(1+ρ^2))))))
  simp only [max_lt_iff] at hW
  obtain ⟨hw,ht',hc,hcap⟩ := hW
  have hw' := (div_lt_iff₀ hσ).mp ht'
  rw [mul_comm W] at hw'
  have hc' := (div_lt_iff₀ hd).mp hc
  rw [mul_comm W] at hc'
  have ha := (div_lt_iff₀ (sub_pos.mpr ha')).mp hcap
  rw [mul_comm W] at ha
  have hW' := hw'.le.trans (mul_le_mul_of_nonneg_right hσ' hw.le)
  refine ⟨W,ρ,σ,A/ρ,B/ρ,(2*J)/ρ,d,?_,hd,fast_cap f ht hr hW' hA ha' ha,
    fast_floor hw ?_ hK hs (min_le_left _ _),slow_floor hw hr' hb hC hd hc'.le hd'⟩
  · refine ⟨hw,hr,hσ,hσ',div_lt_div_of_pos_right hba hr,div_pos hp' hr,
      div_pos (mul_pos (by norm_num) hJ) hr,?_,?_,?_⟩
    · intro x y hx hy
      rw [div_mul_cancel₀ _ hr.ne']
      exact f.lower hA ht (hw'.le.trans hx) hy
    · intro x y hx hy
      rw [div_mul_cancel₀ _ hr.ne']
      exact g.upper hB ht (hw'.le.trans hx) hy
    · intro x y hx hy
      rw [div_mul_cancel₀ _ hr.ne',mul_assoc]
      exact mul_le_mul_of_nonneg_left (hg x hx y hy) (by norm_num)
  · intro x hx
    simpa [f.zero] using hf 0 le_rfl x hx

theorem tops_of_slopes (f : Slope φ p) (g : Slope ψ q) (hp : 2 < p) (hq : q < p) :
    ∃ W δ : ℝ, 0 < W ∧ δ ∈ Ioo (0:ℝ) 1 ∧
      ∀ C : ℝ, ∃ M : ℝ, ∀ L N : ℝ, M < L → L ≤ δ*N →
        ∀ u U v V, Pair φ W L N u U → Pair ψ W L N v V →
          log (gap U u W) - log (gap V v W) < C := by
  obtain ⟨W,r,s,a,b,k,d,c,hd,fa,fb,gb⟩ := controls f g hp hq
  let δ := exp (-(r^2/2)/d)
  have hδ : 0 < δ := exp_pos _
  have hr := c.rho
  have hδ' : δ < 1 :=
    exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (neg_neg_of_pos (div_pos (sq_pos_of_pos hr) (by norm_num))) hd)
  have he : r^2/2 = -d*log δ := by
    unfold δ
    rw [log_exp]
    field_simp
  exact ⟨W,δ,c.pos,⟨hδ,hδ'⟩,separated_tops c hd hδ he.le fa fb gb⟩

theorem bounded_of_comparable (f : Slope φ p) (g : Slope ψ q)
    (hp : 2 < p) (hq : q < p) (S : Set ℝ)
    (h : ∀ W > (0:ℝ), ∃ C R : ℝ, ∀ L ∈ S, ∀ N ∈ S, R < L → L < N →
      ∃ u U v V, Pair φ W L N u U ∧ Pair ψ W L N v V ∧
        C ≤ log (gap U u W) - log (gap V v W)) :
    BddAbove S := by
  obtain ⟨W,δ,hW,hδ,he⟩ := tops_of_slopes f g hp hq
  obtain ⟨C,R,hh⟩ := h W hW
  obtain ⟨M,hM⟩ := he C
  by_contra hn
  have unb (m : ℝ) : ∃ t ∈ S, m < t := by
    by_contra! hb
    exact hn ⟨m,fun _ hs => hb _ hs⟩
  obtain ⟨L,hL,hl⟩ := unb (max M R)
  obtain ⟨N,hN,hn'⟩ := unb (max L (L/δ))
  obtain ⟨hm,hr⟩ := max_lt_iff.mp hl
  obtain ⟨hlt,hfrac⟩ := max_lt_iff.mp hn'
  obtain ⟨u,U,v,V,d,e,hle⟩ := hh L hL N hN hr hlt
  have hcut := (div_lt_iff₀ hδ.1).mp hfrac
  rw [mul_comm N] at hcut
  exact (hM L N hm hcut.le u U v V d e).not_ge hle

end PositiveCycles.Escape
