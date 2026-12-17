/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Ray
public import PositiveCycles.Far.Open
public import PositiveCycles.Examples.SectionReturn
public import PositiveCycles.Examples.Repeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A compact region with a directed turn and a single section interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

open Turn

def spin (f : Field) (s : ℝ) (z : Point) :=
  s*(z.2*(f.eval z).1 - z.1*(f.eval z).2)

def radius (z : Point) := z.2^2+z.1^2

structure Trap (f : Field) where
  K : Set Point
  L : ℝ
  U : ℝ
  s : ℝ
  sign : s = 1 ∨ s = -1
  interval : L < U ∧ U < 0
  compact : IsCompact K
  inward : Turn.Inward f.eval K
  wpos : ∀ z ∈ K, 0 < spin f s z
  axis : ∀ {y : ℝ}, y < 0 → ((0,y) ∈ K ↔ y ∈ Icc L U)
  vertical : ∀ y, (f.eval (0,y)).2 = 0
  edge : ∀ γ : ℝ → Point, γ 0 = (0,L) → HasDerivAt γ (f.eval (γ 0)) 0 →
    (∀ t, γ t ∈ K) → False

namespace Trap

variable {f : Field} (h : Trap f) {T : ℝ}

def omega (z : Point) := spin f h.s z / radius z

theorem ray {y : ℝ} (hy : y ∈ Icc h.L h.U) : (0,y) ∈ h.K :=
  (h.axis (hy.2.trans_lt h.interval.2)).mpr hy

theorem rpos (z : Point) (hz : z ∈ h.K) : 0 < radius z := by
  have ha := h.wpos z hz
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun he => ha.ne (by simp [spin,hx,he])
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx)

theorem speed (z : Point) (hz : z ∈ h.K) : 0 < h.omega z :=
  div_pos (h.wpos _ hz) (h.rpos _ hz)

theorem smooth (z : Point) (hz : z ∈ h.K) : ContDiffAt ℝ 1 h.omega z := by
  have h₁ : ContDiff ℝ 1 (spin f h.s) := by unfold spin Field.eval Quad.eval; fun_prop
  have h₂ : ContDiff ℝ 1 radius := by unfold radius; fun_prop
  exact h₁.contDiffAt.div h₂.contDiffAt (h.rpos _ hz).ne'

theorem back (A : Turn.Family f.eval h.omega h.K T)
    {u t : ℝ} (hu : u < 0) (hz : (0,u) ∈ h.K) (ht : t ∈ Icc 0 T)
    (he : Turn.angle h.omega (A.flow (0,u)) T t = 2*Real.pi) :
    (A.flow (0,u) t).2 < 0 ∧ (A.flow (0,u) t).1 = 0 := by
  let γ := A.flow (0,u)
  have hg : Segment f.eval (0,u) T γ := A.segment _ hz
  have hs : MapsTo γ (Icc 0 T) h.K := A.stays _ hz
  have hc : ContinuousOn h.omega h.K :=
    fun z h' => (h.smooth z h').continuousAt.continuousWithinAt
  have rad (z : Point) : (-z.2)^2+(h.s*z.1)^2 = radius z := by
    rcases h.sign with e|e <;> rw [e,radius] <;> ring
  suffices 0 < -(γ t).2 ∧ h.s*(γ t).1 = 0 by
    refine ⟨neg_pos.mp this.1, (mul_eq_zero.mp this.2).resolve_left ?_⟩
    rcases h.sign with e|e <;> rw [e] <;> norm_num
  apply full_turn (u := fun r => -(γ r).2) (v := fun r => h.s*(γ r).1)
    (θ := Turn.angle h.omega γ T) ht.1 (by simpa [hg.1] using hu)
    (by simp [hg.1]) (angle_zero _ _ _) he
  · intro r h'
    rw [rad]
    exact h.rpos _ (hs (Icc_subset_Icc_right ht.2 h'))
  intro r h'
  have hr := Icc_subset_Icc_right ht.2 h'
  have hd := hg.2 r hr
  refine ⟨_,_,_,(vel_snd hd).neg,(vel_fst hd).const_mul h.s,hg.angle_deriv hc hs _ hr,?_⟩
  rw [omega,rad,div_mul_cancel₀ _ (h.rpos _ (hs hr)).ne']
  unfold spin
  ring

end Trap

end Charts.Chen
end PositiveCycles
