/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReturnOrigin.Flight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single circuit in the band returns to the positive horizontal ray -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.ReturnOrigin

open Examples Turn LocalFlow
namespace Trip

variable {b : ℝ} {g : RingBand b} (f : Trip g) {s : ℝ}

def ret (u : ℝ) := (f.L.flow (ray u) (f.time u)).1
def disp (u : ℝ) := f.ret u - u

theorem positive (hs : s ∈ Icc start b) : 0 < f.time s := by
  rcases (f.bound _ hs).1.eq_or_lt with he|he
  · have hh := f.full _ hs
    rw [← he,angle_zero] at hh
    linarith [Real.pi_pos]
  exact he

theorem back (hs : s ∈ Icc start b) :
    0 < f.ret s ∧ (f.L.flow (ray s) (f.time s)).2 = 0 := by
  let γ := f.L.flow (ray s)
  have hg : Segment song.field.eval (ray s) f.T γ := f.L.segment _ (g.interval hs)
  have hm : MapsTo γ (Icc 0 f.T) g.K := f.L.stays _ (g.interval hs)
  have hc : ContinuousOn Small.speed g.K :=
    fun z hz => (g.smooth z hz).continuousAt.continuousWithinAt
  suffices 0 < (γ (f.time s)).1 ∧ -(γ (f.time s)).2 = 0 from
    ⟨this.1,neg_eq_zero.mp this.2⟩
  apply full_turn (u := fun t => (γ t).1) (v := fun t => -(γ t).2)
    (θ := Turn.angle Small.speed γ f.T) (f.positive hs).le
    (by simpa only [hg.1,ray] using spos.trans_le hs.1) (by simp [hg.1,ray])
    (angle_zero _ _ _) (f.full _ hs)
  · intro t ht
    rw [neg_sq]
    exact g.radius (hm (Icc_subset_Icc_right (f.bound _ hs).2 ht))
  intro t ht
  have hu := Icc_subset_Icc_right (f.bound _ hs).2 ht
  have hd := hg.2 t hu
  refine ⟨_,_,_,vel_fst hd,(vel_snd hd).neg,hg.angle_deriv hc hm _ hu,?_⟩
  rw [neg_sq,Small.speed,show (γ t).1^2+(γ t).2^2 = Small.ρ (γ t) from rfl,
    div_mul_cancel₀ _ (g.radius (hm hu)).ne']
  unfold cross
  ring

theorem stop (hs : s ∈ Icc start b) :
    Segment song.field.eval (ray s) (f.time s) (f.L.flow (ray s)) := by
  have hg := f.L.segment _ (g.interval hs)
  exact ⟨hg.1,fun t ht => hg.2 _ (Icc_subset_Icc_right (f.bound _ hs).2 ht)⟩

theorem terminal (hs : s ∈ Icc start b) :
    flow song.field (ray s) (f.time s) = ray (f.ret s) :=
  ((Arc.positive (f.positive hs).le).mpr (f.stop hs)).value.trans (Prod.ext rfl (f.back hs).2)

theorem continuous : ContinuousOn f.disp (Icc start b) := by
  have hc : ContinuousOn (fun u => (ray u,f.time u)) (Icc start b) :=
    (show Continuous ray by unfold ray; fun_prop).continuousOn.prodMk f.cont
  have hm : MapsTo (fun u => (ray u,f.time u)) (Icc start b)
      (g.K ×ˢ Icc 0 f.T) := fun u hu => ⟨g.interval hu,f.bound _ hu⟩
  exact (f.L.cont.comp hc hm).fst.fst.sub continuousOn_id

theorem zero (hs : s ∈ Icc start b) {D : Orbit} (hd : PeriodicOrbit song.field D)
    (hx : ray s ∈ D) : f.disp s = 0 := by
  have he := Section.flow_mem hd hx (f.time s)
  rw [f.terminal hs] at he
  exact sub_eq_zero.mpr (single hd he hx (f.back hs).1 (spos.trans_le hs.1))

theorem loop (hs : s ∈ Icc start b) (hz : f.disp s = 0) :
    ∃ γ, PeriodicSolution song.field γ (f.time s) ∧ γ 0 = ray s := by
  have he : f.L.flow (ray s) (f.time s) = ray s :=
    Prod.ext (sub_eq_zero.mp hz) (f.back hs).2
  have hn : song.field.eval (ray s) ≠ 0 :=
    fun e => (hit_pos (spos.trans_le hs.1)).ne' (congrArg Prod.snd e)
  obtain ⟨η,hη,h₀,_⟩ := repeat_segment (f.positive hs) (f.stop hs) he hn
  exact ⟨η,hη,h₀⟩

end Trip

end Charts.ReturnOrigin
end PositiveCycles
