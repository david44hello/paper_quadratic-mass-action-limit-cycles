/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coprime.Definitions
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.FinCases

/-! # Removing an arbitrary nonconstant bivariate divisor leaves affine quotients -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coprime

abbrev Poly := MvPolynomial (Fin 2) ℝ
open MvPolynomial

def poly (q : Quad) : Poly :=
  C q.c + C q.x * X 0 + C q.y * X 1 + C q.xx * X 0 ^ 2 +
    C q.xy * X 0 * X 1 + C q.yy * X 1 ^ 2
def value (P : Poly) (z : Point) := MvPolynomial.eval ![z.1,z.2] P

theorem evaluate (q : Quad) (z : Point) : value (poly q) z = q.eval z := by
  simp [value,poly,Quad.eval]

theorem degree (q : Quad) : (poly q).totalDegree ≤ 2 := by
  have hmul (a b : Poly) (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
      (a*b).totalDegree ≤ 2 := (totalDegree_mul _ _).trans (add_le_add ha hb)
  have hcm (c : ℝ) (a : Poly) {n : ℕ} (ha : a.totalDegree ≤ n) :
      (C c * a).totalDegree ≤ n := (totalDegree_mul _ _).trans (by simpa using ha)
  have hx (i : Fin 2) : (X i : Poly).totalDegree ≤ 1 := (totalDegree_X _).le
  have hx' (i : Fin 2) : (X i : Poly).totalDegree ≤ 2 := (hx i).trans (by decide)
  have hq (i : Fin 2) : ((X i : Poly)^2).totalDegree ≤ 2 := (totalDegree_X_pow _ _).le
  unfold poly
  repeat' refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · exact hcm _ _ (hx' 0)
  · exact hcm _ _ (hx' 1)
  · exact hcm _ _ (hq 0)
  · exact hmul _ _ (hcm _ _ (hx 0)) (hx 1)
  · exact hcm _ _ (hq 1)

theorem expansion (P : Poly) (z : Point) :
    value P z = ∑ m ∈ P.support, P.coeff m * (z.1^(m 0) * z.2^(m 1)) := by
  rw [value,eval_eq']
  simp [Fin.prod_univ_two]

def linearPart (P : Poly) : Quad :=
  ⟨value P 0,value P (1,0) - value P 0,value P (0,1) - value P 0,0,0,0⟩

theorem linear_eval {P : Poly} (hp : P.totalDegree ≤ 1) (z : Point) :
    (linearPart P).eval z = value P z := by
  simp only [linearPart,Quad.eval,zero_mul,add_zero,expansion,← Finset.sum_sub_distrib,
    Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have h := (le_totalDegree hm).trans hp
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
  have he : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb]

theorem quotient_degree {q : Quad} {P Q : Poly} (hn : 0 < P.totalDegree)
    (he : poly q = P*Q) : Q.totalDegree ≤ 1 := by
  by_cases hz : Q = 0
  · simp [hz]
  have hp : P ≠ 0 := by intro h; simp [h] at hn
  have hd := degree q
  rw [he,totalDegree_mul_of_isDomain hp hz] at hd
  omega

theorem value_continuous (P : Poly) : Continuous (value P) := by
  have hv : Continuous (fun z : Point => (![z.1,z.2] : Fin 2 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (MvPolynomial.continuous_eval P).comp hv

variable {f : Field}

theorem divide {P : Poly} (hn : 0 < P.totalDegree) (hp : P ∣ poly f.P) (hq : P ∣ poly f.Q) :
    ∃ g, Affine g ∧ Scaled f g (value P) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  refine ⟨⟨linearPart a,linearPart b⟩,by simp [Affine,linearPart],value_continuous P,?_⟩
  intro z
  change (f.P.eval z,f.Q.eval z) = value P z • ((linearPart a).eval z,(linearPart b).eval z)
  rw [linear_eval (quotient_degree hn ha),linear_eval (quotient_degree hn hb),
    ← evaluate,← evaluate,ha,hb]
  simp [value]

end Coprime
end PositiveCycles
