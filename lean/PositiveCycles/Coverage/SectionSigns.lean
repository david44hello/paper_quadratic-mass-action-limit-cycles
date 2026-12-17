/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SectionVariation
public import PositiveCycles.Coverage.SharedSigns
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! # The two section factors act independently on the signs

A nonnegative determinant with isolated zeros gives a positive
integral. Multiplying by the nonzero section factor either preserves
the requested sign or interchanges the two choices.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Transversal

open LocalFlow

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {v : Point}

private theorem path (f H : Field) :
    HasDerivAt (fun s => (pencil f H s).coeffs) H.coeffs (0:ℝ) := by
  simpa only [Variation.coeff_pencil,one_smul] using
    (((hasDerivAt_id' (0:ℝ)).smul_const H.coeffs).const_add f.coeffs)

theorem integral_pos (h : PeriodicSolution f γ T) {H : Field}
    (hr : Rotates f H (range γ)) : 0 < integral f H γ T := by
  have hx := Section.Timing.canonical h
  obtain ⟨w,hw,h₁⟩ := terminal_rotation h hx H hr
  obtain ⟨y,hy,h₂⟩ := terminal_family h hx (pencil f H) H (pencil_zero f H) (path f H)
  rw [h₁.unique h₂] at hw
  exact hw.trans_eq hy

theorem strict (h : PeriodicSolution f γ T) {H : Field}
    (hn : ∀ t, 0 ≤ Variation.force f H γ t)
    (hi : ∀ t, Variation.force f H γ t = 0 → IsolatedZero (Variation.force f H γ) t) :
    0 < integral f H γ T := by
  apply integral_pos h
  refine ⟨?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact hn t
  by_cases hz : Variation.force f H γ 0 = 0
  · obtain ⟨s,hs⟩ := (hi 0 hz).2.exists
    exact ⟨_,mem_range_self s,(hn s).lt_of_ne hs.symm⟩
  · exact ⟨_,mem_range_self 0,(hn 0).lt_of_ne (Ne.symm hz)⟩

private theorem integral_signed (h : PeriodicSolution f γ T) {H : Field} {s : Bool}
    (hh : Pushes f H (range γ) s) : Shared.Signed s (integral f H γ T) := by
  cases s
  · have hp := integral_pos h (H := opposite H) hh
    have hn (a b : Point) : cross a (-b) = -cross a b := by simp [cross]; ring
    change integral f H γ T < 0
    simpa only [integral,opposite_eval,hn,mul_neg,intervalIntegral.integral_neg,neg_pos] using hp
  · exact integral_pos h hh

private theorem orient {b : ℝ} (hb : b ≠ 0) (s : Bool) :
    ∃ t, ∀ k : ℝ, Shared.Signed t (k*b) → Shared.Signed s k := by
  rcases hb.lt_or_gt with h|h
  · refine ⟨!s,?_⟩
    cases s <;> simp [Shared.Signed,mul_pos_iff,mul_neg_iff,h,h.not_gt]
  · refine ⟨s,?_⟩
    cases s <;> simp [Shared.Signed,mul_neg_iff,h,h.not_gt]

private theorem signed_steps {D : ℝ → ℝ} {k : ℝ} {s : Bool} (hD : HasDerivAt D k 0)
    (hz : D 0 = 0) (hk : Shared.Signed s k) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Shared.Signed s (D r) := by
  cases s
  · simpa [Shared.Signed] using eventually_signed hD.fun_neg (by simp [hz]) (neg_pos.mpr hk)
  · exact eventually_signed hD hz hk

private theorem select {D : Field → ℝ} (hD : Response f γ T v D) (h : PeriodicSolution f γ T)
    (hv : cross (f.eval (γ 0)) v ≠ 0) (s : Bool) :
    ∃ t, ∀ H, Pushes f H (range γ) t →
      ∀ᶠ r in 𝓝[>] (0:ℝ), Shared.Signed s (D (pencil f H r)) := by
  obtain ⟨t,ht⟩ := orient hv s
  refine ⟨t,fun H hh => ?_⟩
  obtain ⟨k,hk,he⟩ := hD.2.2 (pencil f H) H (pencil_zero f H) (path f H)
  exact signed_steps hk (by simpa using hD.1) (ht k (he.symm ▸ integral_signed h hh))

theorem prescribe {m : Shared} {η : ℝ → Point} {S : ℝ} {w : Point}
    (hc : range γ ∈ Nest m.field (m.u₁,0)) (hd : range η ∈ Nest m.field (m.u₂,0))
    (hγ : PeriodicSolution m.field γ T) (hη : PeriodicSolution m.field η S)
    (hv : cross (m.field.eval (γ 0)) v ≠ 0) (hw : cross (m.field.eval (η 0)) w ≠ 0)
    {D E : Field → ℝ} (hD : Response m.field γ T v D) (hE : Response m.field η S w E)
    (s t : Bool) : ∃ H, Shared.Allowed H ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      Shared.Signed s (D (pencil m.field H r)) ∧ Shared.Signed t (E (pencil m.field H r)) := by
  obtain ⟨s',hs⟩ := select hD hγ hv s
  obtain ⟨t',ht⟩ := select hE hη hw t
  obtain ⟨H,hh,_,_,h₁,h₂⟩ := Shared.choices hc hd s' t'
  exact ⟨H,hh,(hs H h₁).and (ht H h₂)⟩

end Transversal

end Coverage
end PositiveCycles
