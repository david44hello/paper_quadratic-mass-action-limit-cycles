/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Changes
public import PositiveCycles.Coverage.Phase
public import PositiveCycles.Coverage.Remove

/-! # Signed additivity on a circuit for a field with simple zeros

Factor the field over all real zeros. The logarithm of the residual
contributes zero. For each derivative the remaining change is the change
of the radius, with its sign reversed at a negative determinant.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Slices
open scoped Classical ComplexConjugate

namespace Circuit

def radius (p z : Point) := plane (z-p)

variable {c : Circuit} {f : Field} {p : Point} {a : ℝ}

theorem signed_change (h : c.Change (radius p) a) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    c.Change (fun z => signedVector s (z-p)) (s*a) := by
  rcases hs with rfl | rfl
  · rw [one_mul]
    exact h.congr (fun z _ => by simp [signedVector, radius, plane])
  · rw [neg_one_mul]
    refine h.conjugate.congr ?_
    intro z _
    apply Complex.ext <;> simp [signedVector, radius, plane]

theorem linear_change (h : c.Change (radius p) a) (hd : f.det p ≠ 0) :
    c.Change (derivativeFactor f p) (Real.sign (f.det p)*a) := by
  obtain ⟨g,hg,he⟩ := direction_phase hd
  have hn : c.trace ⊆ {p}ᶜ := by
    intro z hz
    change z ≠ p
    intro hzp
    subst z
    exact h.ne hz (by simp [radius, plane, Complex.ext_iff])
  have hc : c.Change (fun z => Complex.exp (g z)) 0 :=
    of_log (hg.mono hn) (fun _ _ => rfl)
  have hs : Real.sign (f.det p) = 1 ∨ Real.sign (f.det p) = -1 := by
    rcases hd.lt_or_gt with hh | hh
    · exact Or.inr (Real.sign_of_neg hh)
    · exact Or.inl (Real.sign_of_pos hh)
  have hu := hc.mul (signed_change h hs)
  rw [zero_add] at hu
  exact hu.congr (fun z hz => (he z (hn hz)).symm)

theorem index_sum {E : Finset Point} {P : Point → Prop} [DecidablePred P]
    (hE : ∀ z, Equilibrium f z ↔ z ∈ E) (hs : ∀ z ∈ E, f.det z ≠ 0)
    (hw : c.Change (fun z => plane (f.eval z)) (a * (2*π)))
    (hr : ∀ p ∈ E, c.Change (radius p) (if P p then 2*π else 0)) :
    a = ∑ p ∈ E, if P p then Real.sign (f.det p) else 0 := by
  obtain ⟨g,hg,hf⟩ := factor_all hE hs
  have hc : c.Change (fun z => Complex.exp (g z)) 0 :=
    of_log hg.continuousOn (fun _ _ => rfl)
  have hd (p) (hp : p ∈ E) : c.Change (derivativeFactor f p)
      ((if P p then Real.sign (f.det p) else 0) * (2*π)) := by
    have hh := linear_change (hr p hp) (hs p hp)
    by_cases h : P p <;> simpa [h] using hh
  have he := hc.mul (product (f := derivativeFactor f) (E := E)
    (r := fun p => (if P p then Real.sign (f.det p) else 0) * (2*π)) hd)
  rw [zero_add, ← Finset.sum_mul] at he
  exact mul_right_cancel₀ two_pi_pos.ne'
    (hw.unique (he.congr (fun z _ => (hf z).symm)))

end Circuit

end Coverage
end PositiveCycles
