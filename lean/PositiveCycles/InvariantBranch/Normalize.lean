/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Cofactor
public import PositiveCycles.Four.Pull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # An invariant line and its cofactor as affine coordinates -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Charts Four Examples

def Normal (f : Field) := ∀ z : Point, f.P.eval z = z.1*z.2

variable {f : Field} {l m : Line} {p : Point} {S : Orbit}

theorem axis_off (hl : l.proper) (hi : Invariant f l) (hs : PeriodicOrbit f S)
    (hp : Inside S p) : l.eval p ≠ 0 := by
  have hv : l.dir ≠ 0 := by
    intro he
    have ha : l.a = 0 := congrArg Prod.snd he
    have hb : -l.b = 0 := congrArg Prod.fst he
    exact hl.elim (fun h => h ha) (fun h => h (neg_eq_zero.mp hb))
  obtain ⟨t,_,ht⟩ := hp.hit l.dir hv
  intro he
  exact ChordZero.no_invariant_line hs hl ⟨_,ht,by rw [Line.eval_step,he,Line.linear_dir,
    mul_zero,add_zero]⟩ hi

theorem linear_part (hn : m.linear l.dir ≠ 0) :
    ∃ L : Change, ∀ z, L z = (l.linear z,m.linear z) := by
  let d := l.a*m.b-l.b*m.a
  have hd : d ≠ 0 := by
    rw [show d = m.linear l.dir by simp only [Line.linear,Line.dir,d]; ring]
    exact hn
  let L : Change := {
    toFun := fun z => (l.linear z,m.linear z)
    invFun := fun z => ((m.b*z.1-l.b*z.2)/d,(l.a*z.2-m.a*z.1)/d)
    map_add' := by
      intro x y
      apply Prod.ext <;> simp [Line.linear] <;> ring
    map_smul' := by
      intro c x
      apply Prod.ext <;> simp [Line.linear] <;> ring
    left_inv := by
      intro z
      apply Prod.ext <;> simp only [Line.linear] <;> field_simp <;> unfold d <;> ring
    right_inv := by
      intro z
      apply Prod.ext <;> simp only [Line.linear] <;> field_simp <;> unfold d <;> ring }
  exact ⟨L,fun _ => rfl⟩

theorem normalize (hl : l.proper) (hi : Invariant f l) (hs : S ∈ Nest f p) :
    ∃ (L : Change) (w : Point), Normal (pull L w 1 f) ∧
      ∀ z, ((frame L w).symm z).1 = l.eval z := by
  obtain ⟨m,hm⟩ := cofactor hl hi
  have hn := independent hl hm hs.1.1 hs.2 (axis_off hl hi hs.1.1 hs.2.2)
  obtain ⟨M,hM⟩ := linear_part hn
  let w := -M.symm (l.c,m.c)
  have he (z : Point) : (frame M.symm w).symm z = (l.eval z,m.eval z) := by
    rw [frame_back,LinearEquiv.symm_symm,map_sub,show w = -M.symm (l.c,m.c) from rfl,map_neg,
      LinearEquiv.apply_symm_apply,hM,sub_neg_eq_add]
    rfl
  refine ⟨M.symm,w,?_,fun z => congrArg Prod.fst (he z)⟩
  intro y
  obtain ⟨z,rfl⟩ := (frame M.symm w).symm.surjective y
  have hh := congrArg Prod.fst (pulled M.symm w f z)
  rw [LinearEquiv.symm_symm,hM] at hh
  exact hh.trans (by rw [he]; exact hm z)

end InvariantBranch
end PositiveCycles
