/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Opening
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Reduction to a transverse divider with a strictly negative discriminant -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts

/-- A shear of the output, fixing the equilibria and the dividing line. -/
def shear (f : Field) : Field := ⟨⟨0,0,0,0,0,0⟩,f.P⟩

variable {f : Field}

theorem shear_fix {z : Point} (hz : Equilibrium f z) (t : ℝ) :
    Equilibrium (pencil f (shear f) t) z := by
  apply hz.pencil_eq
  have hp : f.P.eval z = 0 := congrArg Prod.fst hz
  exact Prod.ext (by simp [Field.eval,shear,Quad.eval]) hp

theorem shear_slope (f : Field) (t : ℝ) :
    gradient (pencil f (shear f) t) = gradient f := by
  simp [gradient,denom,pencil,Quad.pencil,shear]
  congr 1 <;> ring

theorem focus_pair {p : Point} (he : Equilibrium f p) (hp : PairPersists f p) :
    Focus f p := by
  obtain ⟨C,hc,_⟩ := Set.not_subsingleton_iff.mp (hp.not_singleton he)
  exact Occupied.focus_direct (f := f) (p := p) ⟨C,hc⟩

def GenericExclusion : Prop :=
  ∀ f : Field, Axial f → discriminant f < 0 → lead f * f.P.yy < 0 →
    f.Q.yy ≠ gradient f * f.P.yy → PairPersists f 0 → PairPersists f e₂ → False

theorem generic_suffices (ex : GenericExclusion) : PersistentExclusion := by
  intro f e₀ e₁ hp hq
  have d := axial (focus_pair e₀ hp) (focus_pair e₁ hq)
  have ht := pencil_tendsto f (shear f)
  have hk := small_nonzero (f.Q.yy - gradient f * f.P.yy) _ d.normal
  obtain ⟨t,hn,hp',hq'⟩ := (hk.and (ht.eventually
    ((eventually_eventually_nhds.mpr hp).and (eventually_eventually_nhds.mpr hq)))).exists
  have d' := axial (focus_pair (shear_fix e₀ t) hp') (focus_pair (shear_fix e₁ t) hq')
  obtain ⟨hd,hl⟩ := negative d' hp' hq'
  refine ex _ d' hd hl ?_ hp' hq'
  rw [shear_slope]
  simp only [pencil,shear,Quad.pencil,mul_zero,add_zero]
  intro he
  exact hn (by linarith only [he])

end Plane
end PositiveCycles
