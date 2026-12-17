/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.RepeatIntegral
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! # The first-return formula for any positive period

A positive period is a positive integer multiple of the first period.
The geometric sum is strictly positive even for multiplier one. It
depends on the unperturbed trajectory and the number of traversals,
and works for every coefficient path through the same field.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Transversal

open Variation Examples.Isolation

variable {f : Field} {γ : ℝ → Point} {P T : ℝ} {v : Point}

private theorem multiple (h : PeriodicSolution f γ T) (hp : PeriodicSolution f γ P)
    (hs : ∀ t ∈ Ioo 0 P, γ t ≠ γ 0) : ∃ n : ℕ, 0 < n ∧ T = n*P := by
  let n := ⌊T/P⌋₊
  have hlo : (n:ℝ)*P ≤ T :=
    (le_div_iff₀ hp.1).mp (Nat.floor_le (div_pos h.1 hp.1).le)
  have hhi : T < ((n:ℝ)+1)*P := (div_lt_iff₀ hp.1).mp (Nat.lt_floor_add_one _)
  have he : T = n*P := by
    apply le_antisymm _ hlo
    by_contra! hlt
    apply hs (T-n*P) ⟨sub_pos.mpr hlt,by linarith⟩
    rw [hp.2.1.sub_nat_mul_eq n]
    simpa using h.2.1 0
  refine ⟨n,Nat.pos_of_ne_zero ?_,he⟩
  intro hz
  exact h.1.ne' (by simpa [hz] using he)

theorem any_period (h : PeriodicSolution f γ T) (hv : cross (f.eval (γ 0)) v ≠ 0) :
    ∃ P D a, PeriodicSolution f γ P ∧ (∀ t ∈ Ioo 0 P, γ t ≠ γ 0) ∧
      Response f γ P v D ∧ 0 < a ∧ ∀ (G : ℝ → Field) (H : Field), G 0 = f →
      HasDerivAt (fun s => (G s).coeffs) H.coeffs 0 →
      ∃ k, HasDerivAt (fun s => D (G s)) k 0 ∧
        k * (a * cross (f.eval (γ 0)) v) = integral f H γ T := by
  obtain ⟨P,hp,hl⟩ := Examples.ChordZero.least_period h
  have hs : ∀ t ∈ Ioo 0 P, γ t ≠ γ 0 := fun t ht => by simpa using hl t ht 0
  obtain ⟨D,hD⟩ := response hp hs hv
  obtain ⟨n,hn,he⟩ := multiple h hp hs
  let a := ∑ j ∈ Finset.range n, Real.exp (logMultiplier f γ P) ^ j
  have ha : 0 < a := Finset.sum_pos (fun j _ => pow_pos (Real.exp_pos _) j)
    ⟨0, Finset.mem_range.mpr hn⟩
  refine ⟨P,D,a,hp,hs,hD,ha,?_⟩
  intro G H hg hd
  obtain ⟨k,hk,hk'⟩ := hD.2.2 G H hg hd
  refine ⟨k,hk,?_⟩
  rw [he,repeated hp,← hk',mul_left_comm]

end Transversal

end Coverage
end PositiveCycles
