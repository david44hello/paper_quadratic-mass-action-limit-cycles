/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.ZoomTube
public import PositiveCycles.Finiteness.ZoomSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Exclude accumulation by a new closed orbit in an isolating neighborhood -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Magnify
open Set Filter Topology Plane Spin LocalFlow
open scoped ContDiff

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

variable {r : ℝ} {V : Set Point} {τ : ℝ → ℝ}

theorem actual (hf : Equilibrium f z) (hr : 0 < r)
    (hn : (scaled f z r).eval up ≠ 0) (ht : 0 < T)
    (ha : ExistsAt (scaled f z r) up T) (he : path f z r T = up)
    (hV : ∀ t ∈ Icc 0 T, z + r • path f z r t ∈ V) :
    ∃ C : Orbit, PeriodicOrbit f C ∧ C ⊆ V ∧ z + r • up ∈ C := by
  obtain ⟨η,hη⟩ := ha
  let g := fun t => z + r • η t
  have h₀ : g 0 = z + r • up := by unfold g; rw [hη.1]
  have h₁ : g T = z + r • up := by unfold g; rw [← hη.value]; exact congrArg (fun y => z + r • y) he
  have h : Examples.Turn.Segment f.eval (z + r • up) T g := by
    refine ⟨h₀,?_⟩
    intro t htt
    rw [show g t = z + r • η t from rfl,rescale hf]
    exact (((Arc.positive ht.le).mp hη).2 t htt).const_smul r |>.const_add z
  have hx : f.eval (z + r • up) ≠ 0 := by
    rw [rescale hf]
    exact smul_ne_zero hr.ne' hn
  obtain ⟨ξ,hξ,hx₀,hs⟩ := Examples.Turn.repeat_segment ht h h₁ hx
  refine ⟨_,⟨ξ,T,hξ,rfl⟩,hs.trans ?_,0,hx₀⟩
  rintro _ ⟨t,htt,rfl⟩
  have hm : t ∈ uIcc (0:ℝ) T := by rwa [uIcc_of_le ht.le]
  have hv := hV t htt
  rw [path,hη.agree hm] at hv
  exact hv

theorem impossible (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (d : Accumulation f z) : False := by
  obtain ⟨τ,_,hc,ht,he⟩ := nearby_returns hf hz d
  have hh := hc.eventually (by simp)
  obtain ⟨n,htn,hcn,hen⟩ := (ht.and (d.r_lim.eventually
    (hh.and (eventually_eventually_nhds.mpr he)))).exists
  obtain ⟨g,hg,h₀,hC⟩ := d.images n
  obtain ⟨V,ho,hV,hiso⟩ := hC.1.2
  have hτ : 0 < τ (d.r n) := by rw [htn]; exact hg.1
  have htube := tube (fixed hf hz) (d.pos n) hg h₀ ho hV hcn.continuousAt htn
  have hu : ∀ᶠ r in 𝓝[>] (d.r n), False := by
    have hpos := hcn.continuousAt.eventually (lt_mem_nhds hτ)
    filter_upwards [self_mem_nhdsWithin, (hen.and (hpos.and htube)).filter_mono
      nhdsWithin_le_nhds] with r hr hh'
    have hs : d.r n < r := hr
    have hv : (scaled f z r).eval up ≠ 0 := by
      intro hv'
      exact transversality hf hz r (by rw [hv']; simp [cross])
    obtain ⟨C,hp,hsub,hw⟩ := actual (fixed hf hz) ((d.pos n).trans hs) hv
      hh'.2.1 hh'.2.2.1 hh'.1 hh'.2.2.2
    rw [hiso C hp hsub] at hw
    exact hs.ne ((Coverage.ray_unique hC.1.1 hC.2 up_ne).unique ⟨d.pos n,0,h₀⟩
      ⟨(d.pos n).trans hs,hw⟩)
  exact hu.exists.choose_spec

theorem finite_nest (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (hb : 0 < f.Q.xy) (he : Balance.atZero f ≠ Balance.atInfinity f) :
    (Nest f z).Finite := by
  by_contra hi
  obtain ⟨d⟩ := accumulate hf hz hb he hi
  exact impossible hf hz d

end PositiveCycles.Magnify
