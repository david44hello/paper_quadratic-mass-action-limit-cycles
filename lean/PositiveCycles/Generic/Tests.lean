/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Discriminant
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Polynomial equations for both exceptional sets in coefficient space -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

variable {R S : Type} [CommRing R] [CommRing S]

def leader (x : Coeff → R) :=
  (x (true,3)*x (false,5) - x (true,5)*x (false,3))^2 -
    (x (true,3)*x (false,4) - x (true,4)*x (false,3))*
    (x (true,4)*x (false,5) - x (true,5)*x (false,4))

def entries (x : Coeff → R) (i : Bool) : Form R :=
  ⟨2*x (i,3),x (i,4),2*x (i,5),x (i,1),x (i,2),2*x (i,0)⟩

def test (x : Coeff → R) := Form.discriminant (entries x true) (entries x false)

theorem map_leader (φ : R →+* S) (x : Coeff → R) : φ (leader x) = leader (φ ∘ x) := by
  simp only [leader,Function.comp_apply,map_mul,map_pow,map_sub]

theorem map_test (φ : R →+* S) (x : Coeff → R) : φ (test x) = test (φ ∘ x) := by
  simp only [test,entries,Form.discriminant,disc,Form.det,Form.mixed,Function.comp_apply,
    map_mul,map_pow,map_sub,map_add,map_ofNat]

theorem eval_vars (x : Coeff → ℝ) :
    MvPolynomial.eval x ∘ (MvPolynomial.X : Coeff → MvPolynomial Coeff ℝ) = x := by
  ext
  simp

theorem test_iff (f : Field) : test (coords f) = 0 ↔ ProjectiveBad f := by
  rw [projective_iff,Form.bad_iff,← Complex.ofReal_eq_zero]
  change Complex.ofRealHom (test (coords f)) = 0 ↔ _
  rw [map_test]
  rfl

theorem algebraic :
    ∃ R D : MvPolynomial Coeff ℝ, ∀ f : Field,
      MvPolynomial.eval (coords f) R = resultant f ∧
      (MvPolynomial.eval (coords f) D = 0 ↔ ProjectiveBad f) := by
  refine ⟨leader MvPolynomial.X,test MvPolynomial.X,fun f => ?_⟩
  rw [map_leader,map_test,eval_vars,test_iff]
  exact ⟨rfl,Iff.rfl⟩

end Conics
end PositiveCycles
