/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ExampleLinks.Network
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Affine interpolation on reactant exponent pairs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Examples

def sources (N : Network) := (N.map (fun a => (a.i,a.j))).toFinset

namespace Support

def form (t : ℝ × Point) (i j : ℕ) := t.1 + i*t.2.1 + j*t.2.2

def evaluate (N : Network) : (ℝ × Point) →ₗ[ℝ] (↥(sources N) → ℝ) where
  toFun t e := form t e.val.1 e.val.2
  map_add' := by
    intro a b
    ext
    simp only [form,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' := by
    intro a b
    ext
    simp only [form,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

variable {N : Network} {z w : Point} {t : ℝ × Point} {c : ℝ}

def Relates (N : Network) (z w : Point) (t : ℝ × Point) (c : ℝ) :=
  ∀ i j : ℕ, (i,j) ∈ sources N → z.1^i*z.2^j * form t i j = c * (w.1^i*w.2^j)

theorem absent {i j : ℕ} (h : (i,j) ∉ sources N) (D : Reaction → ℝ) :
    coeff N D i j = 0 := by
  have hn (a : Reaction) (ha : a ∈ N) : ¬ (a.i = i ∧ a.j = j) := by
    rintro ⟨rfl,rfl⟩
    exact h (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
  unfold coeff
  have he : N.map (fun a => if a.i = i ∧ a.j = j then D a else 0) =
      N.map (fun _ => (0:ℝ)) := List.map_congr_left fun a ha => ite_eq_right (hn a ha)
  rw [he]
  simp

theorem weighted (hr : Relates N z w t c) (D : Reaction → ℝ) :
    t.1*(collect N D).eval z + (z.1*t.2.1)*(collect N D).dx z +
      (z.2*t.2.2)*(collect N D).dy z = c*(collect N D).eval w := by
  have hh (i j : ℕ) :
      coeff N D i j * (z.1^i*z.2^j * form t i j) = coeff N D i j * (c * (w.1^i*w.2^j)) := by
    by_cases h : (i,j) ∈ sources N
    · rw [hr i j h]
    · rw [absent h D,zero_mul,zero_mul]
  have h₀ := hh 0 0
  have h₁ := hh 1 0
  have h₂ := hh 0 1
  have h₃ := hh 2 0
  have h₄ := hh 1 1
  have h₅ := hh 0 2
  simp only [form,collect,Quad.eval,Quad.dx,Quad.dy,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h₀ h₁ h₂ h₃ h₄ h₅ ⊢
  linear_combination h₀ + h₁ + h₂ + h₃ + h₄ + h₅

/-- With both evaluations zero, each affine interpolation identity gives
a null vector of the Jacobian in logarithmic coordinates. -/
theorem constant (hz : Positive z) (he : Equilibrium (massAction N) z)
    (he' : Equilibrium (massAction N) w) (hd : (massAction N).det z ≠ 0)
    (hr : Relates N z w t c) : t.2 = 0 := by
  let f := massAction N
  have hh (Q : Quad) (hu : Q.eval z = 0) (hv : Q.eval w = 0)
      (h : t.1*Q.eval z + (z.1*t.2.1)*Q.dx z + (z.2*t.2.2)*Q.dy z = c*Q.eval w) :
      (z.1*t.2.1)*Q.dx z + (z.2*t.2.2)*Q.dy z = 0 := by
    simpa only [hu,hv,mul_zero,zero_add] using h
  have hp := hh f.P (congrArg Prod.fst he) (congrArg Prod.fst he') (weighted hr Reaction.dx)
  have hq := hh f.Q (congrArg Prod.snd he) (congrArg Prod.snd he') (weighted hr Reaction.dy)
  change f.det z ≠ 0 at hd
  apply Prod.ext
  · change t.2.1 = 0
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero hd hz.1.ne')
    unfold Field.det
    linear_combination f.Q.dy z * hp - f.P.dy z * hq
  · change t.2.2 = 0
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero hd hz.2.ne')
    unfold Field.det
    linear_combination f.P.dx z * hq - f.Q.dx z * hp

end Support

end ExampleLinks
end PositiveCycles
