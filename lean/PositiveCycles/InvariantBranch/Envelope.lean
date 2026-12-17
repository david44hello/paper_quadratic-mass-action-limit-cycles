/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Loop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common restoring interval containing the two images -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

variable {m : Model} {e : ℝ} {S D : Orbit}

theorem affine_pos {a b r M : ℝ} (h : 0 < a) (hM : 0 < a+b*M) (hr : r ∈ Icc 0 M) :
    0 < a+b*r := by
  rcases le_total 0 b with hb|hb
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hb hr.1)
  exact hM.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hr.2 hb) _)

theorem envelope (g : Loop m S) (G : Loop m D) (ha : 0 < m.h 1) (he : e = 1 ∨ e = -1) :
    ∃ d : Radius m e, (∀ z ∈ S, (radial e z).1 ≤ d.M) ∧
      ∀ z ∈ D, (radial e z).1 ≤ d.M := by
  have hn : e ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  have hc : Continuous (fun z : Point => (radial e z).1) := by simp only [radial]; fun_prop
  obtain ⟨z,hz,hmax⟩ := (g.compact.union G.compact).exists_isMaxOn
    ⟨_,Or.inl (g.mem 0)⟩ hc.continuousOn
  have hv : 0 < z.1 ∧ 0 < m.h z.1 := hz.elim (fun h => g.valid h) (fun h => G.valid h)
  let b := (radial e z).1
  have hv' : 1+e*b = z.1 := by
    unfold b radial
    rcases he with h|h <;> rw [h] <;> dsimp <;> ring
  obtain ⟨M,hM,hM',hp,hq⟩ : ∃ M : ℝ, 0 < M ∧ b ≤ M ∧ 0 < 1+e*M ∧ 0 < m.h (1+e*M) := by
    rcases lt_or_ge 0 b with h|h
    · exact ⟨b,h,le_rfl,by rw [hv']; exact hv.1,by rw [hv']; exact hv.2⟩
    have h₁ : Continuous (fun t => 1+e*t) := by fun_prop
    have h₂ : Continuous (fun t => m.h (1+e*t)) := by unfold Model.h; fun_prop
    have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < 1+e*t ∧ 0 < m.h (1+e*t) :=
      ((h₁.continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1+e*0))).and
        (h₂.continuousAt.eventually (lt_mem_nhds (by simpa using ha : 0 < m.h (1+e*0))))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨t,ht,ht'⟩ := (hh.and self_mem_nhdsWithin).exists
    exact ⟨t,ht',h.trans (le_of_lt ht'),ht⟩
  have hu (t : ℝ) : m.h (1+e*t) = m.h 1 + m.u*e*t := by unfold Model.h; ring
  have hg (t) (ht : t ∈ Icc 0 M) : 0 < m.h (1+e*t) := by
    rw [hu] at hq ⊢
    exact affine_pos ha hq ht
  refine ⟨⟨M,hn,hM,fun _ h => affine_pos zero_lt_one hp h,hg⟩,?_,?_⟩
  · exact fun _ h => (hmax (Or.inl h)).trans hM'
  · exact fun _ h => (hmax (Or.inr h)).trans hM'

end InvariantBranch
end PositiveCycles
