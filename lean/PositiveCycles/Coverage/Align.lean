/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Frame
public import PositiveCycles.ChartDet

/-! # The two components agree on the two isoclines -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Charts Four

variable {f : Field} {p q w : Point} {I : Isocline f p q} {L : Change}

namespace Axes

theorem chord (h : Axes I L w) (z : Point) :
    ((frame L w).symm z).2 = 0 ↔ I.through.eval z = 0 := by
  obtain ⟨a,b,_,hb,he⟩ := h.row
  rw [he]
  simp [div_eq_zero_iff, hb]

theorem cut (h : Axes I L w) (z : Point) :
    ((frame L w).symm z).1 = 0 ↔ I.divider.eval z = 0 := by
  obtain ⟨a,b,ha,_,he⟩ := h.row
  rw [he]
  simp [div_eq_zero_iff,ha]

theorem at_zero (h : Axes I L w) : (pull L w 1 f).eval 0 = (1,1) := by
  rw [pull_eval,map_zero,add_zero,one_smul,h.unit]

theorem equal_direction (h : Axes I L w) :
    (L.symm I.w).1 = (L.symm I.w).2 ∧ (L.symm I.w).2 ≠ 0 := by
  have hl : I.through.eval w = 0 := (h.chord w).mp (by simp [frame_back])
  have he := cross_map L.symm (f.eval w) I.w
  rw [h.unit,I.factor,hl,zero_mul,mul_zero] at he
  have heq : (L.symm I.w).1 = (L.symm I.w).2 := by
    simp only [cross, one_mul,sub_eq_zero] at he
    exact he.symm
  refine ⟨heq,fun hz => I.nonzero (L.symm.injective ?_)⟩
  rw [map_zero]
  exact Prod.ext (heq.trans hz) hz

theorem same_components (h : Axes I L w) (z : Point) (hz : z.1 = 0 ∨ z.2 = 0) :
    (pull L w 1 f).P.eval z = (pull L w 1 f).Q.eval z := by
  obtain ⟨x,rfl⟩ := (frame L w).symm.surjective z
  have he : cross (f.eval x) I.w = 0 := by
    rw [I.factor]
    exact mul_eq_zero.mpr (hz.symm.imp (h.chord x).mp (h.cut x).mp)
  have he' := cross_map L.symm (f.eval x) I.w
  obtain ⟨hs,hn⟩ := h.equal_direction
  rw [he,mul_zero,← pulled L w f,cross,hs,← sub_mul] at he'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right hn)

theorem opposite_sides (h : Axes I L w) :
    ((frame L w).symm p).1 * ((frame L w).symm q).1 < 0 := by
  obtain ⟨a,b,ha,_,he⟩ := h.row
  rw [he,he]
  change I.divider.eval p/a * (I.divider.eval q/a) < 0
  rw [div_mul_div_comm,← sq]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg I.pos I.neg) (sq_pos_of_ne_zero ha)

end Axes

end Coverage
end PositiveCycles
