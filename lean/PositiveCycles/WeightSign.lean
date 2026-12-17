/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.WeightOrder
public import PositiveCycles.Slices
public import PositiveCycles.Nests
public import PositiveCycles.Quadrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed rotation pair for the preserved opening -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

variable {f : Field} {p q : Point} {C D : Orbit}

theorem Isocline.transverse_positive_direct (I : Isocline f p q) (hC : C ∈ Nest f p) (hw : I.divider.linear I.w ≠ 0) :
    ∀ x ∈ C, 0 < I.divider.eval x := by
  by_contra! hn
  have htrans : ∀ x ∈ C, I.divider.eval x = 0 → I.divider.linear (f.eval x) ≠ 0 :=
    fun _ hx hh hz => hC.1.1.regular hx (I.at_divider hw hh hz)
  obtain ⟨u, _, v, _, hu, hv, hl, hr, hinside⟩ :=
    jordan_slices f C p I.divider hC.1 hC.2.2 I.divider_proper I.pos hn htrans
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
  have hp := (unique_focus hC.1.1).1.unique hs hC.2
  rw [hp] at hline
  exact I.pos.ne' hline

theorem Isocline.positive_direct (I : Isocline f p q) (hC : C ∈ Nest f p) : ∀ x ∈ C, 0 < I.divider.eval x := by
  by_cases hw : I.divider.linear I.w ≠ 0
  · exact I.transverse_positive_direct hC hw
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


namespace Weighted

theorem Choice.left (d : Choice f p q) (hf : Faces f) (hp : Positive p) (hc : C ∈ Nest f p) :
    Rotates f d.H C := by
  have hu := d.I.positive_direct hc
  have hv := positive_of_inside hf hc.1 hc.2.2 hp
  have he (x : Point) : cross (f.eval x) (d.H.eval x) =
      d.M x * (d.I.through.eval x ^ 2 * d.I.divider.eval x) := by
    rw [d.eval,← d.I.rotation_det]
    simp [cross]
    ring
  obtain ⟨x,hx,hne⟩ := hc.2.2.off_line d.I.proper d.I.left
  simp only [Rotates,he]
  exact ⟨fun y hy => mul_nonneg (d.pos y (hv.2 y hy)).le
    (mul_nonneg (sq_nonneg _) (hu _ hy).le),x,hx,
    mul_pos (d.pos x (hv.2 x hx)) (mul_pos (sq_pos_of_ne_zero hne) (hu x hx))⟩

theorem Choice.right (d : Choice f p q) (hf : Faces f) (hq : Positive q) (hd : D ∈ Nest f q) :
    Rotates f (opposite d.H) D := d.reverse.left hf hq hd

theorem Choice.zeros (d : Choice f p q) : Equilibrium d.H p ∧ Equilibrium d.H q := by
  unfold Equilibrium
  rw [d.eval,d.eval,show d.I.perturbation.eval p = 0 from d.I.fixes.1,
    show d.I.perturbation.eval q = 0 from d.I.fixes.2,smul_zero,smul_zero]
  exact ⟨rfl,rfl⟩

end Weighted
end PositiveCycles
