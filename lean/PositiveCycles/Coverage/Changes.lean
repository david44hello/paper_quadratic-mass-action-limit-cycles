/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Circuit
import Mathlib.Tactic.Ring

/-! # Logarithmic corrections, conjugation and finite products -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real
open scoped unitInterval ComplexConjugate

namespace Circuit

variable {c : Circuit} {u v : Point → ℂ} {a : ℝ}

theorem Change.congr (h : c.Change u a) (he : ∀ z ∈ c.trace, u z = v z) :
    c.Change v a := by
  obtain ⟨b,d,l,hb,hd,hl,ha⟩ := h
  exact ⟨b,d,l,fun t => (hb t).trans (he _ (.inl (.inl (mem_range_self _)))),
    fun t => (hd t).trans (he _ (.inl (.inr (mem_range_self _)))),
    fun t => (hl t).trans (he _ (.inr (mem_range_self _))),ha⟩

theorem of_log {g : Point → ℂ} (hg : ContinuousOn g c.trace)
    (he : ∀ z ∈ c.trace, Complex.exp (g z) = u z) : c.Change u 0 := by
  have hb (t) : c.b t ∈ c.trace := .inl (.inl (mem_range_self _))
  have hd (t) : c.d t ∈ c.trace := .inl (.inr (mem_range_self _))
  have hl (t) : c.l t ∈ c.trace := .inr (mem_range_self _)
  refine ⟨⟨_,hg.comp_continuous c.b.continuous hb⟩, ⟨_,hg.comp_continuous c.d.continuous hd⟩,
    ⟨_,hg.comp_continuous c.l.continuous hl⟩, fun t => he _ (hb t), fun t => he _ (hd t),
    fun t => he _ (hl t), ?_⟩
  change (g (c.b 1) - g (c.b 0) + (g (c.d 1) - g (c.d 0)) -
    (g (c.l 1) - g (c.l 0))).im = 0
  rw [c.start, c.corner, c.finish]
  simp only [Complex.sub_im, Complex.add_im]
  ring

theorem Change.conjugate (h : c.Change u a) : c.Change (fun z => conj (u z)) (-a) := by
  obtain ⟨b,d,l,hb,hd,hl,rfl⟩ := h
  let k (g : C(I, ℂ)) : C(I, ℂ) := ⟨fun t => conj (g t), Complex.continuous_conj.comp g.continuous⟩
  refine ⟨k b, k d, k l, ?_, ?_, ?_, ?_⟩
  · intro t; exact (Complex.exp_conj _).trans (congrArg _ (hb t))
  · intro t; exact (Complex.exp_conj _).trans (congrArg _ (hd t))
  · intro t; exact (Complex.exp_conj _).trans (congrArg _ (hl t))
  · have he (g : C(I, ℂ)) : jump (k g) = conj (jump g) := (map_sub (starRingEnd ℂ) (g 1) (g 0)).symm
    rw [he, he, he, ← map_add, ← map_sub, Complex.conj_im]

theorem product {E : Finset Point} {f : Point → Point → ℂ} {r : Point → ℝ}
    (h : ∀ p ∈ E, c.Change (f p) (r p)) :
    c.Change (fun z => ∏ p ∈ E, f p z) (∑ p ∈ E, r p) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact of_log (g := fun _ => 0) continuousOn_const (fun _ _ => Complex.exp_zero)
  | @insert p E hp ih =>
    simp only [Finset.prod_insert hp, Finset.sum_insert hp]
    exact (h _ (Finset.mem_insert_self p E)).mul (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

end Circuit

end Coverage
end PositiveCycles
