/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.RawFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Both damping signs without an upper bound on the exponent -/

@[expose] public section
noncomputable section
namespace PositiveCycles.ExactFrame
open Set Filter Topology Charts Four Plane

variable {f : Field} {p q : Point} {m : Form} {u : ℝ}

namespace Loose
open Examples Cherkas
variable {C : Orbit} {z : Point}

theorem first (h : f.P = ⟨1,0,0,0,1,0⟩) (z : Point) :
    (f.eval z).1 = 1+z.1*z.2 := by simp [Field.eval,h,Quad.eval]

theorem avoids (h : f.P = ⟨1,0,0,0,1,0⟩) (hc : PeriodicOrbit f C) (hz : z ∈ C) :
    z.1 ≠ 0 := by
  obtain ⟨γ,T,hγ,rfl⟩ := hc
  obtain ⟨s,rfl⟩ := hz
  have hd (t : ℝ) : HasDerivAt (fun u => (γ u).1) (1+(γ t).1*(γ t).2) t := by
    rw [← Loose.first h]
    exact vel_fst (hγ.2.2.1 t)
  intro he
  obtain ⟨⟨t,ht,hh⟩,_⟩ := Slices.both_signs (continuous_fst.comp hγ.continuous)
    (hγ.2.1.comp Prod.fst) hγ.1 he hd (by intro t ht; change (γ t).1 = 0 at ht; simp [ht])
  change (γ t).1 = 0 at ht
  norm_num [ht] at hh

theorem same_side (h : f.P = ⟨1,0,0,0,1,0⟩) (hc : PeriodicOrbit f C) (hi : Inside C z)
    {w : Point} (hw : w ∈ C) : 0 < z.1*w.1 := by
  obtain ⟨s,_,hs⟩ := hi.hit (0,1) (by simp)
  let A := z + s • ((0,1) : Point)
  have ha : A.1 = z.1 := by simp [A]
  have hm : 0 < z.1*A.1 := by rw [← ha]; exact mul_self_pos.mpr (Loose.avoids h hc hs)
  by_contra! hn
  have ht : IsPreconnected C := by
    obtain ⟨γ,T,hγ,rfl⟩ := hc
    exact isPreconnected_range hγ.continuous
  obtain ⟨a,ha',hz⟩ := ht.intermediate_value hw hs
    (show Continuous (fun u : Point => z.1*u.1) by fun_prop).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hn,hm.le⟩)
  exact mul_ne_zero (left_ne_zero_of_mul hm.ne') (Loose.avoids h hc ha') hz

theorem circuit (h : f.P = ⟨1,0,0,0,1,0⟩) (hc : C ∈ Nest f z) :
    Circuit (damp f) (force f) z.1 (chart f '' C) := by
  obtain ⟨⟨⟨γ,T,hγ,rfl⟩,_⟩,_,hi⟩ := hc
  have hg : PeriodicOrbit f (range γ) := ⟨γ,T,hγ,rfl⟩
  have hn (t : ℝ) := Loose.avoids h hg (mem_range_self t)
  let w (t : ℝ) := H f (γ t).1
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun t =>
    (H_deriv f (hn t)).continuousAt.comp (f := Prod.fst ∘ γ)
      (continuous_fst.comp hγ.continuous).continuousAt
  obtain ⟨S,hS,e,he⟩ := time_change hγ.1 hw (fun t => H_pos f (hn t))
    (hγ.2.1.comp fun a => H f a.1)
  refine ⟨fun t => chart f (γ (e t)),S,hS,?_,?_,fun t =>
    Loose.same_side h hg hi (w := γ (e t)) (mem_range_self (e t)),?_,?_⟩
  · intro t
    change chart f (γ (e (t+S))) = chart f (γ (e t))
    rw [(he t).1,hγ.2.1 (e t)]
  · change range (chart f ∘ γ ∘ e) = _
    rw [range_comp,e.surjective.range_comp]
  · intro t
    have hd := hγ.2.2.1 (e t)
    have hx := (vel_fst hd).comp t (he t).2
    have hy := (vel_snd hd).comp t (he t).2
    rw [Loose.first h,mul_comm] at hx
    rw [mul_comm] at hy
    exact hx.prodMk (after_change (f := f) (x := fun s => (γ (e s)).1)
      (y := fun s => (γ (e s)).2) (hn (e t)) hx hy)
  · obtain ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,hne⟩ := varies hi
    exact ⟨e.symm s,e.symm t,by simpa only [Cherkas.chart,e.apply_symm_apply] using hne⟩


theorem mixed (h : f.P = ⟨1,0,0,0,1,0⟩) (hc : 0 < f.Q.yy) (ho : p.1 < 0 ∧ 0 < q.1)
    (hl : Occupied f p) (hr : Occupied f q) : 0 < f.Q.xy := by
  obtain ⟨C,hC⟩ := hl
  obtain ⟨D,hD⟩ := hr
  have h₁ := Loose.circuit h hC
  have h₂ := Loose.circuit h hD
  obtain ⟨z,hz,hn⟩ := (changes ho.1.ne h₁ hc).1
  obtain ⟨w,hw,hm⟩ := (changes ho.2.ne' h₂ hc).1
  obtain ⟨γ,_,_,_,he,ha,_⟩ := h₁
  obtain ⟨η,_,_,_,he',hb,_⟩ := h₂
  rw [← he] at hz
  rw [← he'] at hw
  obtain ⟨s,rfl⟩ := hz
  obtain ⟨t,rfl⟩ := hw
  have hx := neg_of_mul_pos_right (ha s) ho.1.le
  have hy := pos_of_mul_pos_right (hb t) ho.2.le
  by_contra! hh
  unfold W2 at hn hm
  have hn' : 0 < f.Q.y*(γ s).1 := by
    linarith only [hn,hc,mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg (γ s).1)]
  have hm' : 0 < f.Q.y*(η t).1 := by
    linarith only [hm,hc,mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg (η t).1)]
  exact (neg_of_mul_pos_left hn' hx.le).not_ge (pos_of_mul_pos_left hm' hy.le).le


end Loose

theorem raw_mixed (d : Loaded m) (s : Raw m u) : 0 < s.system.Q.xy := by
  have hp := s.occupied d.first
  have hq := s.occupied d.other
  rcases mul_neg_iff.mp s.sides with hh|hh
  · exact Loose.mixed s.first s.power hh.symm hq hp
  exact Loose.mixed s.first s.power hh hp hq

end PositiveCycles.ExactFrame
