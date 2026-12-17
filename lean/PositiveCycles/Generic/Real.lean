/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Definitions
import Mathlib.Data.Finset.Card

/-! # Conjugation leaves a fourth intersection real -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

open scoped ComplexConjugate

def includeReal (p : Point) : Z := (p.1,p.2)
def realPart (z : Z) : Point := (z.1.re,z.2.re)
def conjugate (z : Z) : Z := (conj z.1,conj z.2)

@[simp] theorem real_point (p : Point) : realPart (includeReal p) = p := rfl

theorem of_real (f : Field) (p : Point) : common f (includeReal p) ↔ Equilibrium f p := by
  simp [common,includeReal,eval,Equilibrium,Field.eval,Quad.eval,Prod.mk_eq_zero,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_add]

theorem jac_real (f : Field) (p : Point) : jac f (includeReal p) = f.det p := by
  simp [jac,includeReal,dx,dy,Field.det,Quad.dx,Quad.dy]

theorem eval_conj (p : Quad) (z : Z) : eval p (conjugate z) = conj (eval p z) := by
  simp [eval,conjugate]

theorem common_conj {f : Field} {z : Z} (h : common f z) : common f (conjugate z) := by
  simp [common,eval_conj,h.1,h.2]

theorem fixed_of_three {E : Finset Z} (he : E.card = 4)
    (hc : ∀ z ∈ E, conjugate z ∈ E) {p q r : Point}
    (hp : includeReal p ∈ E) (hq : includeReal q ∈ E) (hr : includeReal r ∈ E)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ z ∈ E, includeReal (realPart z) = z := by
  classical
  have hi : Function.Injective includeReal := Function.LeftInverse.injective real_point
  have hh : ({includeReal p,includeReal q,includeReal r} : Finset Z).card = 3 := by
    simp [hi.ne hpq,hi.ne hpr,hi.ne hqr]
  intro z hz
  suffices hf : conjugate z = z from Prod.ext (Complex.conj_eq_iff_re.mp (congrArg Prod.fst hf))
    (Complex.conj_eq_iff_re.mp (congrArg Prod.snd hf))
  by_contra hn
  let A : Finset Z := {includeReal p,includeReal q,includeReal r}
  have hs (w : Z) (hw : w ∈ A) : conjugate w = w := by
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> simp [conjugate,includeReal]
  have hza : z ∉ A := fun hm => hn (hs _ hm)
  have hca : conjugate z ∉ A := by
    intro hm
    apply hn
    exact (hs _ hm).symm.trans (by simp [conjugate])
  have hle := Finset.card_le_card (show insert (conjugate z) (insert z A) ⊆ E from
    Finset.insert_subset (hc z hz) (Finset.insert_subset hz
      (Finset.insert_subset hp (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hr)))))
  rw [Finset.card_insert_of_notMem (by simp [hn,hca]),Finset.card_insert_of_notMem hza,
    show A.card = 3 from hh,he] at hle
  omega

end Conics

open Conics

theorem Generic.finite {f : Field} (h : Generic f) : {p | Equilibrium f p}.Finite := by
  obtain ⟨E,_,he⟩ := h.four
  exact (E.finite_toSet.image realPart).subset fun p hp =>
    ⟨includeReal p,(he _).mp ((of_real f p).mpr hp),rfl⟩

theorem Generic.simple {f : Field} (h : Generic f) (p : Point) (hp : Equilibrium f p) :
    f.det p ≠ 0 := by
  have hn := h.transverse _ ((of_real f p).mpr hp)
  simpa [jac_real] using hn

theorem Generic.of_three {f : Field} (h : Generic f) {p q r : Point}
    (hp : Equilibrium f p) (hq : Equilibrium f q) (hr : Equilibrium f r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : FourSimple f := by
  classical
  obtain ⟨E,hcard,he⟩ := h.four
  have hc (z) (hz : z ∈ E) := (he _).mp (common_conj ((he z).mpr hz))
  have hm (p) : Equilibrium f p ↔ includeReal p ∈ E := (of_real f p).symm.trans (he _)
  have hf := fixed_of_three hcard hc ((hm _).mp hp) ((hm _).mp hq) ((hm _).mp hr) hpq hpr hqr
  refine ⟨⟨E.image realPart,?_,?_⟩,h.simple⟩
  · exact (Finset.card_image_of_injOn (fun x hx y hy hxy =>
      (hf x hx).symm.trans ((congrArg includeReal hxy).trans (hf y hy)))).trans hcard
  · intro x
    rw [hm,Finset.mem_image]
    exact ⟨fun hx => ⟨_,hx,rfl⟩,fun ⟨z,hz,he⟩ => he ▸ (hf z hz).symm ▸ hz⟩

end PositiveCycles
