/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Invariant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The second isocline misses both closed orbits -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

theorem Line.zero_of_parallel {l : Line} {w u : Point}
    (hw : l.linear w ≠ 0) (hc : cross u w = 0) (hu : l.linear u = 0) : u = 0 := by
  unfold cross at hc
  unfold Line.linear at hu hw
  apply Prod.ext
  · change u.1 = 0
    apply (mul_eq_zero.mp _).resolve_left hw
    linear_combination l.b * hc + w.1 * hu
  · change u.2 = 0
    apply (mul_eq_zero.mp _).resolve_left hw
    linear_combination -l.a * hc + w.2 * hu

variable {f : Field} {p q : Point} {C : Orbit}

theorem Isocline.at_divider (I : Isocline f p q) (hw : I.divider.linear I.w ≠ 0)
    {x : Point} (hx : I.divider.eval x = 0) (ht : I.divider.linear (f.eval x) = 0) :
    Equilibrium f x :=
  Line.zero_of_parallel hw (by rw [I.factor, hx, mul_zero]) ht

theorem Isocline.transverse_positive (I : Isocline f p q) (z : QuadraticTheory)
    (s : JordanSlices) (hC : C ∈ Nest f p) (hw : I.divider.linear I.w ≠ 0) :
    ∀ x ∈ C, 0 < I.divider.eval x := by
  by_contra! hn
  have htrans : ∀ x ∈ C, I.divider.eval x = 0 → I.divider.linear (f.eval x) ≠ 0 :=
    fun _ hx hh hz => hC.1.1.regular hx (I.at_divider hw hh hz)
  obtain ⟨u, _, v, _, hu, hv, hl, hr, hinside⟩ :=
    s f C p I.divider hC.1 hC.2.2 I.divider_proper I.pos hn htrans
  let w := fun t : ℝ => (1-t) • u + t • v
  let g := fun t : ℝ => I.divider.linear (f.eval (w t))
  have hcont : Continuous g := by
    unfold g Line.linear Field.eval Quad.eval w
    fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Ioo (g 0) (g 1) by simpa [g, w] using And.intro hl hr)
  have hline : I.divider.eval (w t) = 0 := by
    simp only [w, Line.eval, Line.linear, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hu hv ⊢
    linear_combination (1-t)*hu + t*hv
  have hs : Surrounds f C (w t) := ⟨I.at_divider hw hline he, hinside t ht⟩
  have hp := (z.unique f C hC.1).unique hs hC.2
  rw [hp] at hline
  exact I.pos.ne' hline

theorem Isocline.positive (I : Isocline f p q) (z : QuadraticTheory)
    (s : JordanSlices) (hC : C ∈ Nest f p) : ∀ x ∈ C, 0 < I.divider.eval x := by
  by_cases hw : I.divider.linear I.w ≠ 0
  · exact I.transverse_positive z s hC hw
  obtain ⟨a, ha⟩ := Line.multiple I.nonzero (not_ne_iff.mp hw)
  let g := fun x => a * I.through.eval x
  have hg : Continuous g := continuous_const.mul I.through.continuous_eval
  have he (x) : I.divider.linear (f.eval x) = g x * I.divider.eval x := by
    rw [ha, I.factor, ← mul_assoc]
  have hd : I.divider.dir ≠ 0 := by
    intro hz
    have hh : I.divider.b = 0 ∧ I.divider.a = 0 := by simpa [Line.dir, Prod.ext_iff] using hz
    exact I.divider_proper.elim (fun h => h hh.2) (fun h => h hh.1)
  obtain ⟨t, _, ht⟩ := hC.2.2.hit I.divider.dir hd
  have hp : 0 < I.divider.eval (p + t • I.divider.dir) := by
    simpa only [Line.eval_step, Line.linear_dir, mul_zero, add_zero] using I.pos
  intro x hx
  by_contra! hneg
  have hc : IsPreconnected C := by
    obtain ⟨γ, T, hγ, rfl⟩ := hC.1.1
    exact isPreconnected_range hγ.continuous
  obtain ⟨y, hy, hz⟩ := hc.intermediate_value hx ht I.divider.continuous_eval.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg, hp.le⟩)
  exact hp.ne' (scalar_invariant hC.1.1 hg he hy hz _ ht)

end PositiveCycles
