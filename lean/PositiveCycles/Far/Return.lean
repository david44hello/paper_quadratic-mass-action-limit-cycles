/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.Annulus
public import PositiveCycles.Examples.SectionReturn
public import PositiveCycles.Examples.Repeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A clockwise circuit from the downward axis -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

open Examples Turn

def radius (z : Point) := (1-z.2)^2+z.1^2
def omega (z : Point) := W z / radius z

namespace Trap

variable (h : Trap) {T : ℝ}

theorem wpos (z : Point) (hz : z ∈ S h.d h.e) : 0 < W z := h.cutoff.1.trans_le hz.2

theorem rpos (z : Point) (hz : z ∈ S h.d h.e) : 0 < radius z := by
  have ha := h.wpos z hz
  by_cases hx : z.1 = 0
  · have hy : 1-z.2 ≠ 0 := fun he => ha.ne (by simp [W,angle,hx,← sub_eq_zero.mp he])
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx)

theorem speed (z : Point) (hz : z ∈ S h.d h.e) : 0 < omega z :=
  div_pos (h.wpos _ hz) (h.rpos _ hz)

theorem smooth (z : Point) (hz : z ∈ S h.d h.e) : ContDiffAt ℝ 1 omega z := by
  have h₁ : ContDiff ℝ 1 W := by unfold W angle P Q; fun_prop
  have h₂ : ContDiff ℝ 1 radius := by unfold radius; fun_prop
  exact h₁.contDiffAt.div h₂.contDiffAt (h.rpos _ hz).ne'

theorem back (L : Turn.Family song.field.eval omega (S h.d h.e) T)
    {u t : ℝ} (hu : u < 1) (hz : (0,u) ∈ S h.d h.e) (ht : t ∈ Icc 0 T)
    (he : Turn.angle omega (L.flow (0,u)) T t = 2*Real.pi) :
    (L.flow (0,u) t).2 < 1 ∧ (L.flow (0,u) t).1 = 0 := by
  let γ := L.flow (0,u)
  have hg : Segment song.field.eval (0,u) T γ := L.segment _ hz
  have hs : MapsTo γ (Icc 0 T) (S h.d h.e) := L.stays _ hz
  have hc : ContinuousOn omega (S h.d h.e) :=
    fun z h' => (h.smooth z h').continuousAt.continuousWithinAt
  suffices 0 < 1 - (γ t).2 ∧ (γ t).1 = 0 from ⟨sub_pos.mp this.1,this.2⟩
  apply full_turn (u := fun s => 1 - (γ s).2) (v := fun s => (γ s).1)
    (θ := Turn.angle omega γ T) ht.1 (by simpa only [hg.1] using sub_pos.mpr hu)
    (by simp only [hg.1]) (angle_zero _ _ _) he
  · exact fun _ h' => h.rpos _ (hs (Icc_subset_Icc_right ht.2 h'))
  intro s h'
  have hsT := Icc_subset_Icc_right ht.2 h'
  have hd := hg.2 s hsT
  rw [field] at hd
  refine ⟨_,_,_,(vel_snd hd).const_sub 1,vel_fst hd,hg.angle_deriv hc hs _ hsT,?_⟩
  rw [omega,show (1-(γ s).2)^2+(γ s).1^2 = radius (γ s) from rfl,
    div_mul_cancel₀ _ (h.rpos _ (hs hsT)).ne']
  simp only [W,angle]
  ring

end Trap

end Charts.Far
end PositiveCycles
