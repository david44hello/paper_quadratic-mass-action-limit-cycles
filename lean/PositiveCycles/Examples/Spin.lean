/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Rotation
public import PositiveCycles.Examples.FrameOrbit
public import PositiveCycles.Examples.TimeReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Angular velocity in an affine chart -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter Topology

def angular (z w : Point) :=
  (toLocal z).1*(2*w.1-w.2) - (toLocal z).2*w.1

theorem angular_pos {z : Point} (h : z ∈ K) : 0 < angular z (baseField.eval z) := by
  rw [angular,(local_equations z).2,(local_equations z).1]
  have ha : AnnulusUV (toLocal z).1 (toLocal z).2 := h
  exact (show 0 < 199*rSq (toLocal z).1 (toLocal z).2/100 by linarith [ha.pos]).trans
    (estimates _ _ ha.pos ha.2.2).2.2.2

namespace Frame

def spins (c : Frame) (G : Field) : Prop :=
  ∀ z ∈ K, 0 < angular z (c.L (G.eval (c.e z)))

def smooth (c : Frame) : Prop :=
  ContDiff ℝ 1 c.e.symm ∧ ContDiff ℝ 1 c.L

def coord (c : Frame) (y : Point) := toLocal (c.e.symm y)
def ω (c : Frame) (G : Field) (y : Point) :=
  angular (c.e.symm y) (c.L (G.eval y)) / ((c.coord y).1^2+(c.coord y).2^2)

variable {G : Field} {c : Frame} {y : Point}

theorem radius_pos (hy : y ∈ c.e '' K) : 0 < (c.coord y).1^2+(c.coord y).2^2 := by
  have ha : AnnulusUV (c.coord y).1 (c.coord y).2 := preimage_mem hy
  have hp := ha.pos
  rw [rSq] at hp
  linarith [sq_nonneg (c.coord y).2]

theorem omega_pos (h : c.spins G) (hy : y ∈ c.e '' K) : 0 < c.ω G y := by
  have hh := h _ (preimage_mem hy)
  rw [c.e.apply_symm_apply] at hh
  exact div_pos hh (radius_pos hy)

theorem omega_smooth (h : c.smooth) (G : Field) (y : Point) (hy : y ∈ c.e '' K) :
    ContDiffAt ℝ 1 (c.ω G) y := by
  obtain ⟨he,hl⟩ := h
  have hg := G.smooth
  have ha : ContDiff ℝ 1 (fun z => angular (c.e.symm z) (c.L (G.eval z))) := by
    unfold angular toLocal
    fun_prop
  have hb : ContDiff ℝ 1 (fun z => (c.coord z).1^2 + (c.coord z).2^2) := by
    unfold coord toLocal
    fun_prop
  exact ha.contDiffAt.div hb.contDiffAt (radius_pos hy).ne'

theorem backward_inward (h : c.controls G) :
    Turn.Inward (reverseField G).eval (c.e '' K) := by
  intro γ h₀ hd
  rw [reverse_eval] at hd
  have hh := c.deriv hd
  rw [c.odd] at hh
  have hn := StrictBounds.enters (γ := c.e.symm ∘ γ) (preimage_mem h₀) (bounds h h₀) hh
  filter_upwards [hn] with t ht
  exact ⟨_,interior_subset ht,c.e.apply_symm_apply _⟩

theorem spins_near {X : Type*} [TopologicalSpace X] {x : X} (c : Frame) (F : X → Field)
    (hv : Continuous (fun y : X × Point => (F y.1).eval y.2))
    (hv₀ : ∀ z, c.L ((F x).eval (c.e z)) = baseField.eval z) :
    ∀ᶠ y in 𝓝 x, c.spins (F y) := by
  apply compact_K.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y z => 0 < angular z (c.L ((F y).eval (c.e z))))
  intro z hz
  have ha : Continuous (fun y : X × Point => (y.1,c.e y.2)) := by fun_prop
  have hc : Continuous (fun y : X × Point => c.L ((F y.1).eval (c.e y.2))) :=
    c.cont.comp (hv.comp ha)
  have hu : Continuous (fun y : X × Point => angular y.2 (c.L ((F y.1).eval (c.e y.2)))) := by
    unfold angular toLocal
    fun_prop
  have hp : 0 < angular z (c.L ((F x).eval (c.e z))) := by rw [hv₀]; exact angular_pos hz
  exact (hu.tendsto (x,z)).eventually (lt_mem_nhds hp)

end Frame

end PositiveCycles.Examples
