/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.ZoomReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A genuine closed segment in the isolating neighborhood gives a second vertical hit -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Magnify
open Set Filter Topology Plane Spin LocalFlow
open scoped ContDiff

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

variable {r : ℝ} {V : Set Point} {τ : ℝ → ℝ}

theorem sample_ready (hf : Equilibrium f z) (hr : 0 < r)
    (hγ : PeriodicSolution f γ T) (h₀ : γ 0 = z + r • up) (ht : 0 ≤ t) :
    Ready ((scaled f z r).coeffs,up,t) := by
  let η := fun s => r⁻¹ • (γ s-z)
  have hn : η 0 = up := by simp [η,h₀,inv_smul_smul₀ hr.ne']
  have hη (s) : z + r • η s = γ s := by simp [η, smul_inv_smul₀ hr.ne']
  have hp : PeriodicSolution (scaled f z r) η T := by
    refine ⟨hγ.1,fun s => by simp [η,hγ.2.1 s],?_,?_⟩
    · intro s
      have hs := ((hγ.2.2.1 s).sub_const z).const_smul r⁻¹
      have ha := rescale hf r (η s)
      rw [hη] at ha
      rw [ha,inv_smul_smul₀ hr.ne'] at hs
      exact hs
    obtain ⟨u,v,hne⟩ := hγ.2.2.2
    exact ⟨u,v,fun he => hne (by rw [← hη u,← hη v,he])⟩
  simpa only [hn] using propagated hp t ht

theorem ready_comp {i : ℝ × ℝ → Data} {a : ℝ × ℝ}
    (hi : ContinuousAt i a) (h : Ready (i a)) :
    ContinuousAt (fun w => flowMap flow (i w)) a :=
  h.1.continuousAt.tendsto.comp hi.tendsto

theorem tube (hf : Equilibrium f z) (hr : 0 < r)
    (hγ : PeriodicSolution f γ T) (h₀ : γ 0 = z + r • up)
    (ho : IsOpen V) (hV : range γ ⊆ V)
    (hc : ContinuousAt τ r) (he : τ r = T) :
    ∀ᶠ s in 𝓝 r, ExistsAt (scaled f z s) up (τ s) ∧
      ∀ t ∈ Icc 0 (τ s), z + s • path f z s t ∈ V := by
  have hx : ContinuousAt (fun s => ((scaled f z s).coeffs,up,τ s)) r :=
    (smooth_coeffs f z).continuous.continuousAt.prodMk (continuousAt_const.prodMk hc)
  have hy : Ready ((scaled f z r).coeffs,up,τ r) := by
    rw [he]
    exact sample_ready hf hr hγ h₀ hγ.1.le
  have hh : ∀ᶠ s in 𝓝 r, ∀ u ∈ Icc (0:ℝ) 1, z + s • path f z s (u*τ s) ∈ V := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have ht : 0 ≤ u * τ r := mul_nonneg hu.1 (he.symm ▸ hγ.1.le)
    have hd := sample_ready hf hr hγ h₀ ht
    have ha : ContinuousAt (fun w : ℝ × ℝ =>
        ((scaled f z w.1).coeffs,up,w.2*τ w.1)) (r,u) :=
      ((smooth_coeffs f z).continuous.comp continuous_fst).continuousAt.prodMk
        (continuousAt_const.prodMk (continuousAt_snd.mul (hc.comp continuousAt_fst)))
    have hi := ready_comp ha hd
    simp only [flowMap,ofCoeffs_coeffs] at hi
    have hb : ContinuousAt (fun w : ℝ × ℝ => z + w.1 • path f z w.1 (w.2*τ w.1)) (r,u) :=
      continuousAt_const.add (continuousAt_fst.smul hi)
    apply hb.eventually
    apply ho.mem_nhds
    change z + r • path f z r (u*τ r) ∈ V
    rw [recover hf hr hγ h₀]
    exact hV (mem_range_self _)
  have ht : 0 < τ r := he.symm ▸ hγ.1
  filter_upwards [hx.eventually hy.2,hh,hc.eventually (lt_mem_nhds ht)] with s hs hsub hpos
  refine ⟨hs,?_⟩
  intro t h
  simpa only [div_mul_cancel₀ _ hpos.ne'] using hsub (t/τ s)
    ⟨div_nonneg h.1 hpos.le,(div_le_one hpos).mpr h.2⟩

end PositiveCycles.Magnify
