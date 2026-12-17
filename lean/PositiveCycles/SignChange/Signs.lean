/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Windows
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-sided signs and parity of analytic order -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace SignChange

def Changes (D : ℝ → ℝ) (s : ℝ) : Prop :=
  IsolatedZero D s ∧ ∃ k : ℝ, (∀ᶠ t in 𝓝[<] s, k*D t < 0) ∧
    ∀ᶠ t in 𝓝[>] s, 0 < k*D t
def Semi (D : ℝ → ℝ) (s : ℝ) : Prop :=
  IsolatedZero D s ∧ ∃ k : ℝ, ∀ᶠ t in 𝓝[≠] s, 0 < k*D t

variable {D : ℝ → ℝ} {s : ℝ}

theorem opposite {a b k : ℝ} (ha : k*a < 0) (hb : 0 < k*b) : a*b < 0 := by
  apply neg_of_mul_neg_right _ (sq_nonneg k)
  rw [show k^2*(a*b) = k*a*(k*b) by ring]
  exact mul_neg_of_neg_of_pos ha hb

theorem same {a b k : ℝ} (ha : 0 < k*a) (hb : 0 < k*b) : 0 < a*b := by
  apply pos_of_mul_pos_right _ (sq_nonneg k)
  rw [show k^2*(a*b) = k*a*(k*b) by ring]
  exact mul_pos ha hb

theorem exclusive (h : Semi D s) (k : Changes D s) : False := by
  obtain ⟨_,a,ha⟩ := h
  obtain ⟨_,b,hl,hr⟩ := k
  obtain ⟨x,hx,hx'⟩ := (hl.and (ha.filter_mono (nhdsLT_le_nhdsNE s))).exists
  obtain ⟨y,hy,hy'⟩ := (hr.and (ha.filter_mono (nhdsGT_le_nhdsNE s))).exists
  exact (opposite hx hy).not_ge (same hx' hy').le

theorem order {D : ℝ → ℝ} {s : ℝ} (ha : AnalyticAt ℝ D s) (hz : IsolatedZero D s) :
    ∃ n : ℕ, 0 < n ∧ analyticOrderAt D s = n ∧
      (Semi D s ↔ Even n) ∧ (Changes D s ↔ Odd n) := by
  have hn : analyticOrderAt D s ≠ ⊤ := by
    intro he
    obtain ⟨_,h,h'⟩ := (hz.2.and ((analyticOrderAt_eq_top.mp he).filter_mono
      nhdsWithin_le_nhds)).exists
    exact h h'
  let n := analyticOrderNatAt D s
  have he : analyticOrderAt D s = n := (Nat.cast_analyticOrderNatAt hn).symm
  obtain ⟨g,hg,hne,hfac⟩ := ha.analyticOrderAt_eq_natCast.mp he
  have hp : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have h := hfac.self_of_nhds
    rw [hz.1,hzero,pow_zero,one_smul] at h
    exact hne h.symm
  have hc : ∀ᶠ t in 𝓝 s, 0 < g s*g t :=
    (continuousAt_const.mul hg.continuousAt).eventually (lt_mem_nhds (mul_self_pos.mpr hne))
  have hf : ∀ᶠ t in 𝓝 s, g s*D t = (t-s)^n * (g s*g t) := by
    filter_upwards [hfac] with t ht
    rw [ht,smul_eq_mul,mul_left_comm]
  have hs (heven : Even n) : Semi D s := by
    refine ⟨hz,g s,?_⟩
    filter_upwards [(hf.and hc).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hts
    rw [ht.1]
    exact mul_pos (heven.pow_pos (sub_ne_zero.mpr hts)) ht.2
  have hd (hodd : Odd n) : Changes D s := by
    refine ⟨hz,g s,?_,?_⟩
    · filter_upwards [(hf.and hc).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hts
      rw [ht.1]
      exact mul_neg_of_neg_of_pos (hodd.pow_neg_iff.mpr (sub_neg.mpr hts)) ht.2
    · filter_upwards [(hf.and hc).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hts
      rw [ht.1]
      exact mul_pos (pow_pos (sub_pos.mpr hts) n) ht.2
  refine ⟨n,hp,he,⟨fun h => ?_,hs⟩,⟨fun h => ?_,hd⟩⟩
  · exact Nat.not_odd_iff_even.mp fun ho => exclusive h (hd ho)
  · exact Nat.not_even_iff_odd.mp fun hev => exclusive (hs hev) h

end SignChange
end PositiveCycles
