/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Simple

/-! # Persistence of a pair under an affine change of coordinates -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

/-- The field in global coordinates whose expression in the frame is g. -/
def push (L : Change) (w : Point) (g : Field) :=
  pull L.symm (L.symm (-w)) 1 g

theorem push_eval (L : Change) (w : Point) (g : Field) (z : Point) :
    (push L w g).eval ((frame L w) z) = L (g.eval z) := by
  rw [push,pull_eval,one_smul]
  change L (g.eval (L.symm (-w) + L.symm (w + L z))) = _
  rw [← map_add,neg_add_cancel_left,LinearEquiv.symm_apply_apply]

theorem fields_equal {f g : Field} (he : ∀ x, f.eval x = g.eval x) : f = g :=
  (sample_eval f).symm.trans ((congrArg sample (funext he)).trans (sample_eval g))

theorem pull_push (L : Change) (w : Point) (g : Field) : pull L w 1 (push L w g) = g := by
  apply fields_equal
  intro z
  rw [pull_eval,one_smul]
  change L.symm ((push L w g).eval ((frame L w) z)) = _
  rw [push_eval,LinearEquiv.symm_apply_apply]

theorem push_pull (L : Change) (w : Point) (f : Field) : push L w (pull L w 1 f) = f := by
  apply fields_equal
  intro z
  obtain ⟨y,rfl⟩ := (frame L w).surjective z
  rw [push_eval,pull_eval,one_smul,LinearEquiv.apply_symm_apply]
  rfl

theorem pull_persistence (L : Change) (w : Point) {f : Field} {p : Point}
    (h : PairPersists f p) :
    PairPersists (pull L w 1 f) ((frame L w).symm p) := by
  have hc : Continuous (push L w) := pull_continuous _ _ _
  have ht := hc.tendsto (pull L w 1 f)
  rw [push_pull] at ht
  filter_upwards [ht.eventually h] with g hg
  intro he
  have hp : Equilibrium (push L w g) p := by
    rw [Equilibrium,← (frame L w).apply_symm_apply p,push_eval,
      show g.eval ((frame L w).symm p) = 0 from he,map_zero]
  have hn := pull_pair L w (hg hp)
  rwa [pull_push] at hn

end Plane
end PositiveCycles
