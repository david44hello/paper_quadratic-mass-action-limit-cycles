/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Orientation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # Translation and reflection of the two sides with opposite monotonicity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

namespace Orientation

variable {l a r : ℝ} {F g : ℝ → ℝ} (o : Orientation l a r F g)

theorem right_mem {x : ℝ} (hx : x ∈ Ioo 0 (r-a)) : a+x ∈ Ioo a r :=
  ⟨lt_add_of_pos_right a hx.1,by linarith [hx.2]⟩

theorem left_mem {x : ℝ} (hx : x ∈ Ioo 0 (a-l)) : a-x ∈ Ioo l a :=
  ⟨by linarith [hx.2],sub_lt_self _ hx.1⟩

def plus : Side where
  A x := F (a+x)
  B x := g (a+x)
  l := l-a
  u := r-a
  σ := o.σ
  left := sub_neg.mpr o.strip.left
  right := sub_pos.mpr o.strip.right
  smoothA := o.strip.smoothF.comp (f := fun x => a+x) (by fun_prop) (fun _ => in_plus)
  smoothB := o.strip.smoothG.comp (f := fun x => a+x) (by fun_prop) (fun _ => in_plus)
  atA := by simpa using o.strip.atF
  atB := by simpa using o.strip.atG
  pos x hx := by
    have hm := right_mem hx
    exact pos_of_mul_pos_right (o.strip.restoring _ ⟨o.strip.left.trans hm.1,hm.2⟩ hm.1.ne')
      (sub_nonneg.mpr hm.1.le)
  initial := by
    rw [o.plus_deriv (x := 0) (by simpa using (show a ∈ Ioo l r from ⟨o.strip.left,o.strip.right⟩)),add_zero]
    exact o.initial
  ordered := by
    intro x hx y hy hxy
    have hx' := right_mem hx
    have hy' := right_mem hy
    have hl : Ioo a r ⊆ Ioo l r := Ioo_subset_Ioo_left o.strip.left.le
    simp only [o.plus_ratio (hl hx'),o.plus_ratio (hl hy')]
    exact o.right hx' hy' (by linarith)

def minus : Side where
  A x := F (a-x)
  B x := -g (a-x)
  l := a-r
  u := a-l
  σ := -o.σ
  left := sub_neg.mpr o.strip.right
  right := sub_pos.mpr o.strip.left
  smoothA := o.strip.smoothF.comp (f := fun x => a-x) (by fun_prop) (fun _ => in_minus)
  smoothB := (o.strip.smoothG.comp (f := fun x => a-x) (by fun_prop) (fun _ => in_minus)).neg
  atA := by simpa using o.strip.atF
  atB := by simp [o.strip.atG]
  pos x hx := by
    have hm := left_mem hx
    exact neg_pos.mpr (neg_of_mul_pos_right
      (o.strip.restoring _ ⟨hm.1,hm.2.trans o.strip.right⟩ hm.2.ne) (sub_nonpos.mpr hm.2.le))
  initial := by
    rw [o.minus_deriv (x := 0) (by simpa using (show a ∈ Ioo l r from ⟨o.strip.left,o.strip.right⟩)),sub_zero,neg_mul_neg]
    exact o.initial
  ordered := by
    intro x hx y hy hxy
    have hx' := left_mem hx
    have hy' := left_mem hy
    have hr : Ioo l a ⊆ Ioo l r := Ioo_subset_Ioo_right o.strip.right.le
    simp only [o.minus_ratio (hr hx'),o.minus_ratio (hr hy'),neg_mul,neg_lt_neg_iff]
    exact o.left hy' hx' (by linarith)

theorem opposing : Opposing o.plus o.minus := by
  change (o.σ = 1 ∧ -o.σ = -1) ∨ (-o.σ = 1 ∧ o.σ = -1)
  rcases o.sign with h|h <;> simp [h]

end Orientation

end Lienard.Pairing
end PositiveCycles
