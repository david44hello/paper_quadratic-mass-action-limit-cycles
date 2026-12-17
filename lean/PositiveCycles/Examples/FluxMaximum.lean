/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Match
public import PositiveCycles.Examples.FluxSign
public import PositiveCycles.Examples.Interior
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # A maximizing radial chord between two periodic images -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Flux

open Set Filter Topology Isolation

def chords (S T : Orbit) : Set Pair := (S ×ˢ T) ∩ ({z | align z = 0} ∩ {z | 0 ≤ dot z})

variable {S T : Orbit} {x y : Point} {k : ℝ}

theorem dot_pos_of_sign (hx : x-p ≠ 0) (hk : 0 < k) (he : y-p = k • (x-p)) : 0 < dot (x,y) := by
  change 0 < inner₂ (x-p) (y-p)
  rw [he]
  convert mul_pos hk (square_pos hx) using 1
  simp only [square,inner₂,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem dot_pos (hx : x ∈ K) (hk : 0 < k) (he : y-p = k • (x-p)) : 0 < dot (x,y) :=
  dot_pos_of_sign (off_center hx) hk he

theorem dot_cont : Continuous dot := by unfold dot inner₂; fun_prop

theorem maximum_of_sign (hs : PeriodicOrbit baseField S) (ht : PeriodicOrbit baseField T)
    (hi : Inside T p) : ∃ z ∈ chords S T, IsMaxOn flux (chords S T) z := by
  have ha : Continuous align := by unfold align cross; fun_prop
  have hc : IsCompact (chords S T) := (hs.compact.prod ht.compact).inter_right
    ((isClosed_eq ha continuous_const).inter (isClosed_le continuous_const dot_cont))
  apply hc.exists_isMaxOn _ continuous_flux.continuousOn
  obtain ⟨x,hx⟩ := hs.nonempty
  have hn : x-p ≠ 0 := sub_ne_zero.mpr (fun he => hs.regular hx (he.symm ▸ fixed_points.1))
  obtain ⟨k,hk,hy⟩ := hi.hit (x-p) hn
  have hk' : 0 < k := hk.lt_of_ne (fun h => hi.1 (by simpa [← h] using hy))
  have he : p+k • (x-p)-p = k • (x-p) := add_sub_cancel_left _ _
  refine ⟨(x,p+k • (x-p)),⟨hx,hy⟩,?_,(dot_pos_of_sign hn hk' he).le⟩
  change cross (x-p) (p+k • (x-p)-p) = 0
  rw [he]
  simp only [cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem maximum (hs : PeriodicOrbit baseField S) (ht : PeriodicOrbit baseField T)
    (_hS : S ⊆ K) (hT : T ⊆ K) : ∃ z ∈ chords S T, IsMaxOn flux (chords S T) z :=
  maximum_of_sign hs ht (annular_instability ht hT).2.2

theorem max_contradiction_of_sign {γ η : ℝ → Point}
    (hg : motion γ) (hh : motion η) (hγ : ∀ t, γ t ∈ S) (hη : ∀ t, η t ∈ T)
    (hx : 0 < cross (baseField.eval (γ 0)) (γ 0-p))
    (hy : 0 < cross (baseField.eval (η 0)) (η 0-p))
    (hdiv : ∀ k > (0:ℝ), η 0-p = k • (γ 0-p) →
      ∀ s ∈ Icc 0 1, 0 < divergence (mix (γ 0,η 0) s))
    (hne : γ 0 ≠ η 0)
    (ha : align (γ 0,η 0) = 0) (hd : 0 ≤ dot (γ 0,η 0))
    (hm : IsMaxOn flux (chords S T) (γ 0,η 0)) : False := by
  have h₁ : γ 0-p ≠ 0 := fun h => by rw [h] at hx; simp [cross] at hx
  have h₂ : η 0-p ≠ 0 := fun h => by rw [h] at hy; simp [cross] at hy
  obtain ⟨k,hk,he⟩ := radial_pair_of_sign h₁ h₂ ha hd
  obtain ⟨τ,h₀,ht,hmatch⟩ := match_direction_of_sign hg hh hy he
  let z := fun t => (γ t,η (τ t))
  let v := (baseField.eval (γ 0),deriv τ 0 • baseField.eval (η 0))
  have hz : z 0 = (γ 0,η 0) := by simp [z,h₀]
  have hder : HasDerivAt z v 0 := by
    have h₂ := (hh (τ 0)).scomp 0 ht.hasDerivAt
    rw [h₀] at h₂
    exact (hg 0).prodMk h₂
  have hp : 0 < dot (z 0) := by rw [hz]; exact dot_pos_of_sign h₁ hk he
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), 0 < dot (z t) :=
    ((dot_cont.continuousAt.comp hder.continuousAt).eventually (lt_mem_nhds hp))
  have hmax : IsLocalMax (flux ∘ z) 0 := by
    filter_upwards [hmatch,hv] with t h₁ h₂
    simp only [Function.comp_apply,hz]
    exact hm (show z t ∈ chords S T from ⟨⟨hγ _,hη _⟩,h₁.trans ha,h₂.le⟩)
  have h₁ : form (z 0).1 v.1 = 0 := by simp only [hz,v,form,cross]; ring
  have h₂ : form (z 0).2 v.2 = 0 := by
    simp only [hz,v,form,cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hzero := hmax.hasDerivAt_eq_zero (variation hder h₁ h₂)
  rw [hz] at hzero
  exact signed_integral_of_sign hx (hdiv k hk he) hne hk he
    (match_speed hg hh he h₀ ht hmatch) hzero

theorem max_contradiction {γ η : ℝ → Point}
    (hg : motion γ) (hh : motion η) (hγ : ∀ t, γ t ∈ S) (hη : ∀ t, η t ∈ T)
    (hx : γ 0 ∈ K) (hy : η 0 ∈ K) (hne : γ 0 ≠ η 0)
    (ha : align (γ 0,η 0) = 0) (hd : 0 ≤ dot (γ 0,η 0))
    (hm : IsMaxOn flux (chords S T) (γ 0,η 0)) : False :=
  max_contradiction_of_sign hg hh hγ hη (angular_cross hx) (angular_cross hy)
    (fun _ hk he s hs => divergence_pos (radial_segment hx hy hk he s hs)) hne ha hd hm

end Flux

end PositiveCycles.Examples
