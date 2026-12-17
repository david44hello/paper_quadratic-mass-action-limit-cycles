/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coprime.Dilation
public import PositiveCycles.Coprime.Periodic

/-! # A continuous scalar multiple of an affine field has no limit cycle -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coprime

variable {f g : Field} {γ : ℝ → Point} {T : ℝ} {S : Orbit}
variable {w : Point → ℝ}

theorem FixedSign.restrict {V : Orbit} (h : FixedSign w V) (hs : S ⊆ V) : FixedSign w S :=
  h.imp (fun he z hz => he z (hs hz)) (fun he z hz => he z (hs hz))

theorem no_scaled (h : Scaled f g w) (ha : Affine g) (S : Orbit) : ¬ LimitCycle f S := by
  rintro ⟨hs,U,ho,hU,hu⟩
  obtain ⟨V,hv,hV,hc⟩ := neighborhood h hs
  apply no_affine ha S
  refine ⟨(periodic_iff h (hc.restrict hV)).mp hs,U ∩ V,ho.inter hv,subset_inter hU hV,?_⟩
  intro D hd hD
  exact hu D ((periodic_iff h (hc.restrict (hD.trans inter_subset_right))).mpr hd)
    (hD.trans inter_subset_left)

def unitX : Field := ⟨⟨1,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def unitY : Field := ⟨⟨0,0,0,0,0,0⟩,⟨1,0,0,0,0,0⟩⟩

theorem components (h : LimitCycle f S) :
    (∃ z, f.P.eval z ≠ 0) ∧ (∃ z, f.Q.eval z ≠ 0) := by
  constructor
  · by_contra! hp
    refine no_scaled (f := f) (g := unitY) (w := f.Q.eval) ?_ (by simp [Affine,unitY]) S h
    exact ⟨f.smooth.continuous.snd,fun z => by
      change (f.P.eval z,f.Q.eval z) = _
      rw [hp]
      simp [unitY,Field.eval,Quad.eval]⟩
  · by_contra! hq
    refine no_scaled (f := f) (g := unitX) (w := f.P.eval) ?_ (by simp [Affine,unitX]) S h
    exact ⟨f.smooth.continuous.fst,fun z => by
      change (f.P.eval z,f.Q.eval z) = _
      rw [hq]
      simp [unitX,Field.eval,Quad.eval]⟩

end Coprime
end PositiveCycles
