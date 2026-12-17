/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Shared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The second isocline and the chord as the two coordinate axes -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Charts Four

variable {f : Field} {p q w : Point} {I : Isocline f p q} {L : Change}

def divided (l : Line) (a : ℝ) : Line := ⟨l.a/a,l.b/a,l.c/a⟩

theorem divided_linear (l : Line) (a : ℝ) (z : Point) :
    (divided l a).linear z = l.linear z / a := by
  simp only [Line.linear,divided]
  ring

theorem frame_independent (I : Isocline f p q) :
    I.through.linear I.divider.dir ≠ 0 := by
  obtain ⟨t,ht⟩ := Line.parametrize I.proper I.left I.right
  have he : I.divider.linear I.through.dir ≠ 0 := by
    intro hz
    have h := (congrArg I.divider.eval ht).symm.trans_lt I.neg
    rw [Line.eval_step,hz,mul_zero,add_zero] at h
    exact I.pos.not_gt h
  intro h
  apply he
  simp only [Line.linear,Line.dir] at h ⊢
  linarith

theorem axis_rows (I : Isocline f p q) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ L : Change, ∀ z, L.symm z = (I.divider.linear z / a, I.through.linear z / b) := by
  have hn : (divided I.through b).linear (divided I.divider a).dir ≠ 0 := by
    have he : (divided I.through b).linear (divided I.divider a).dir =
        I.through.linear I.divider.dir / (a*b) := by
      simp only [Line.linear, Line.dir, divided]
      field_simp
    rw [he]
    exact div_ne_zero (frame_independent I) (mul_ne_zero ha hb)
  obtain ⟨M,hM⟩ := InvariantBranch.linear_part hn
  refine ⟨M.symm,fun z => ?_⟩
  rw [LinearEquiv.symm_symm,hM,divided_linear,divided_linear]

structure Axes (I : Isocline f p q) (L : Change) (w : Point) : Prop where
  between : ∃ t ∈ Ioo (0:ℝ) 1, w = p + t • (q-p)
  row : ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
    ∀ z, (frame L w).symm z = (I.divider.eval z / a, I.through.eval z / b)
  unit : L.symm (f.eval w) = (1,1)

theorem center_offset {l : Line} (h : l.eval w = 0) (z : Point) :
    l.linear (z-w) = l.eval z := by
  have he := l.eval_step w (z-w) 1
  rw [one_smul,add_sub_cancel,h,zero_add,one_mul] at he
  exact he.symm

theorem axes_exist (I : Isocline f p q) (hne : p ≠ q) (hp : Occupied f p) (hq : Occupied f q) :
    ∃ L w, Axes I L w := by
  obtain ⟨t,ht,hl,hk,hb,ha⟩ := cross_point I hne hp hq
  let w := p + t • (q-p)
  obtain ⟨L,hL⟩ := axis_rows I ha hb
  refine ⟨L,w,⟨t,ht,rfl⟩,⟨_,_,ha,hb,fun z => ?_⟩,?_⟩
  · rw [frame_back,hL,center_offset hk,center_offset hl]
  · rw [hL,div_self ha,div_self hb]

end Coverage
end PositiveCycles
