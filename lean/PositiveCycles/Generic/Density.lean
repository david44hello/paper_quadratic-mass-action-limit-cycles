/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Bezout
public import PositiveCycles.Generic.Tests
public import PositiveCycles.Coefficient
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.Roots

/-! # A line to a regular example avoids both exceptional loci generically -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

def difference (q p : Quad) : Quad :=
  ⟨q.c-p.c,q.x-p.x,q.y-p.y,q.xx-p.xx,q.xy-p.xy,q.yy-p.yy⟩

def direction (g f : Field) : Field := ⟨difference g.P f.P,difference g.Q f.Q⟩

theorem endpoint (g f : Field) : pencil f (direction g f) 1 = g := by
  simp [pencil,direction,difference,Quad.pencil]

theorem coords_pencil (f g : Field) (t : ℝ) (i : Coeff) :
    coords (pencil f g t) i = coords f i + t*coords g i := by
  obtain ⟨b,k⟩ := i
  cases b <;> fin_cases k <;> rfl

/-- Restriction of a polynomial in all twelve coefficients to an affine pencil. -/
theorem restrict (f g : Field) (P : MvPolynomial Coeff ℝ) :
    ∃ q : Polynomial ℝ, ∀ t : ℝ, q.eval t = MvPolynomial.eval (coords (pencil f g t)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    exact ⟨p'+q',fun t => by rw [Polynomial.eval_add,hp',hq',map_add]⟩
  | mul_X p i hp =>
    obtain ⟨p',hp'⟩ := hp
    refine ⟨p'*(Polynomial.C (coords f i)+Polynomial.X*Polynomial.C (coords g i)),fun t => ?_⟩
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      hp',map_mul,MvPolynomial.eval_X,coords_pencil]

theorem dense_nonzero (P : MvPolynomial Coeff ℝ) (g : Field)
    (hg : MvPolynomial.eval (coords g) P ≠ 0) :
    Dense {f : Field | MvPolynomial.eval (coords f) P ≠ 0} := by
  intro f
  obtain ⟨q,hq⟩ := restrict f (direction g f) P
  have hne : q ≠ 0 := by
    intro he
    have hh := hq 1
    rw [endpoint,he,Polynomial.eval_zero] at hh
    exact hg hh.symm
  apply mem_closure_of_tendsto (pencil_tendsto f (direction g f))
  have hl := (nhdsGT_le_nhdsNE (0:ℝ)).trans (nhdsNE_le_cofinite _)
  filter_upwards [(Polynomial.eventually_eval_ne_zero_cofinite hne).filter_mono hl] with t ht
  exact (hq t) ▸ ht

theorem test_product :
    ∃ P : MvPolynomial Coeff ℝ, ∀ f : Field, Generic f ↔ MvPolynomial.eval (coords f) P ≠ 0 := by
  obtain ⟨R,D,he⟩ := algebraic
  refine ⟨R*D,fun f => ?_⟩
  rw [map_mul,mul_ne_zero_iff,(he f).1,← infinity_iff,Ne,(he f).2]
  exact ⟨fun h => ⟨h.infinity,(transverse_iff h.infinity).mp h.transverse⟩,
    fun ⟨hi,hb⟩ => ⟨hi,(transverse_iff hi).mpr hb,bezout hi ((transverse_iff hi).mpr hb)⟩⟩

end Conics
end PositiveCycles
