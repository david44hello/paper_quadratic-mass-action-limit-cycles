/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Spin
public import PositiveCycles.Examples.Section
public import PositiveCycles.Examples.TurnTime
import Mathlib.Tactic.Ring

/-! # One turn returns to the same ray -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Frame

open Set Turn

variable {c : Frame} {G : Field} {T : ℝ}

def ray (c : Frame) (u : ℝ) := c.e (fromLocal (u,0))

theorem coord_ray (c : Frame) (u : ℝ) : c.coord (c.ray u) = (u,0) := by
  rw [coord,ray,c.e.symm_apply_apply,local_right]

theorem ray_mem (c : Frame) {u : ℝ} (h : AnnulusUV u 0) : c.ray u ∈ c.e '' K := by
  apply mem_image_of_mem
  change Annulus (fromLocal (u,0))
  rw [Annulus,local_right]
  exact h

theorem at_ray {y : Point} (h : (c.coord y).2 = 0) : y = c.ray (c.coord y).1 := by
  have he : ((c.coord y).1,(0:ℝ)) = c.coord y := Prod.ext rfl h.symm
  rw [ray,he,coord,local_left,c.e.apply_symm_apply]

theorem continuous_coord (c : Frame) : Continuous c.coord := by unfold coord toLocal; fun_prop
theorem continuous_ray (c : Frame) : Continuous c.ray := by unfold ray fromLocal; fun_prop

theorem returns_to_ray (hc : c.smooth)
    (L : Family (reverseField G).eval (c.ω G) (c.e '' K) T)
    {u t : ℝ} (hu : 0 < u) (hx : c.ray u ∈ c.e '' K) (ht : t ∈ Icc 0 T)
    (he : angle (c.ω G) (L.flow (c.ray u)) T t = 2*Real.pi) :
    0 < (c.coord (L.flow (c.ray u) t)).1 ∧ (c.coord (L.flow (c.ray u) t)).2 = 0 := by
  let γ := L.flow (c.ray u)
  have hγ : Segment (reverseField G).eval (c.ray u) T γ := L.segment _ hx
  have hs := L.stays _ hx
  have ho : ContinuousOn (c.ω G) (c.e '' K) :=
    fun z hz => (omega_smooth hc _ z hz).continuousAt.continuousWithinAt
  apply full_turn (u := fun s => (c.coord (γ s)).1) (v := fun s => (c.coord (γ s)).2)
    (θ := angle (c.ω G) γ T) ht.1 (by simpa only [hγ.1,coord_ray] using hu)
    (by simp only [hγ.1,coord_ray]) (angle_zero _ _ _) he
  · exact fun s h => radius_pos (hs (Icc_subset_Icc_right ht.2 h))
  · intro s h
    have hsT := Icc_subset_Icc_right ht.2 h
    have hd := hγ.2 s hsT
    rw [reverse_eval] at hd
    have hh := c.deriv hd
    rw [c.odd] at hh
    obtain ⟨hx',hy'⟩ := local_derivatives hh
    refine ⟨_,_,_,hx',hy',hγ.angle_deriv ho hs _ hsT,?_⟩
    rw [ω,div_mul_cancel₀ _ (radius_pos (hs hsT)).ne']
    simp only [angular,coord,Prod.fst_neg,Prod.snd_neg]
    ring

end Frame

end PositiveCycles.Examples
