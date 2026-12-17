/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Strips
public import PositiveCycles.Examples.Radial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-! # All periodic images avoid the inner energy sublevel -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Strip

open Set Filter Topology

def lower := 1000*μ/(32*1001)

theorem lower_pos : 0 < lower := by norm_num [lower,μ]

variable {S : Orbit} {z : Point}

theorem radius_pos (hs : PeriodicOrbit baseField S) (hz : z ∈ S) : 0 < ρ z := by
  apply Oval.norm_pos
  intro he
  have hh : z = p := by
    rw [← local_left z,he]
    norm_num [fromLocal,p]
  exact hs.regular hz (hh.symm ▸ fixed_points.1)

theorem below_inner {u v : ℝ} (h : 0 < rSq u v) (hr : rSq u v ≤ R^2)
    (he : energy u v ≤ μ/32) : energyRate u v < 0 := by
  have hh := estimates u v h hr
  have h₁ := (abs_lt.mp hh.1).1
  have h₂ := (abs_lt.mp hh.2.2.1).2
  have h₃ : 24*rSq u v < 19*μ/20 := by linarith [mu_pos]
  linarith only [h₂,mul_lt_mul_of_pos_right h₃ h]

theorem low_impossible (hs : PeriodicOrbit baseField S)
    (hz : z ∈ S) (hl : ρ z < lower) : False := by
  have hh := radius_pos hs hz
  have hb : lower < R^2 := by norm_num [lower,R,μ]
  have hR := hl.trans hb
  have he : E z < μ/32 := by
    have h₁ := (abs_lt.mp (estimates _ _ hh hR.le).1).2
    unfold E
    unfold ρ lower at hl
    linarith
  have hc := hs.compact.inter_right (isClosed_le continuous_ρ (continuous_const (y := R^2)))
  obtain ⟨x,⟨hx,hxR⟩,hm⟩ := hc.exists_isMinOn ⟨z,hz,hR.le⟩ continuous_E.continuousOn
  have hxE : E x < μ/32 := (hm ⟨hz,hR.le⟩).trans_lt he
  have hxR' : ρ x < R^2 := lt_of_le_of_ne hxR fun h' =>
    hxE.not_ge ((show μ/32 ≤ μ/16 by linarith [mu_pos]).trans (rim_energy _ _ h').le)
  obtain ⟨γ,hγ,hr,hd⟩ := hs.rebase hx
  have hmin : IsLocalMin (E ∘ γ) 0 := by
    have hv : ∀ᶠ t in 𝓝 (0:ℝ), ρ (γ t) < R^2 :=
      (continuous_ρ.continuousAt.comp (hd 0).continuousAt).eventually
        (gt_mem_nhds (show ρ (γ 0) < R^2 by rwa [hγ]))
    filter_upwards [hv] with t ht
    simp only [Function.comp_apply,hγ]
    exact hm ⟨hr ▸ mem_range_self t,ht.le⟩
  have heq := hmin.hasDerivAt_eq_zero (energy_deriv (hd 0))
  rw [hγ] at heq
  exact (below_inner (radius_pos hs hx) hxR hxE.le).ne heq

theorem lower_bound (hs : PeriodicOrbit baseField S) (hz : z ∈ S) : lower ≤ ρ z :=
  le_of_not_gt (low_impossible hs hz)

end Strip

end PositiveCycles.Examples
