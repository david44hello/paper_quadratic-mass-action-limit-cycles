/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReturnOrigin.Return
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! # One-sided return slopes, including at the outer boundary -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.ReturnOrigin

open Examples LocalFlow Real
open scoped ContDiff
namespace Trip

variable {b : ℝ} {g : RingBand b} (f : Trip g) {s : ℝ} {γ : ℝ → Point}

theorem track_smooth (hγ : PeriodicSolution song.field γ (f.time s)) (h₀ : γ 0 = ray s) :
    ContDiffAt ℝ ω Small.track (s,f.time s) := by
  let k := fun q : Point => (song.field.coeffs,ray q.1,q.2)
  have hc : ContDiff ℝ ω k := by unfold k ray; fun_prop
  have hd := (propagated hγ _ hγ.1.le).1
  rw [h₀] at hd
  exact hd.comp (s,f.time s) (f := k) hc.contDiffAt

theorem end_deriv (hγ : PeriodicSolution song.field γ (f.time s)) (h₀ : γ 0 = ray s) :
    HasDerivAt (Small.path s) (song.field.eval (ray s)) (f.time s) := by
  have he : γ (f.time s) = ray s := by simpa only [zero_add,h₀] using hγ.2.1 0
  have hh : Small.path s = γ := by
    funext t
    change flow song.field (ray s) t = _
    rw [← h₀,reference hγ]
  rw [hh]
  simpa only [he] using hγ.2.2.1 (f.time s)

theorem local_time (hs : s ∈ Ioc start b) (hz : f.disp s = 0)
    (hγ : PeriodicSolution song.field γ (f.time s)) (h₀ : γ 0 = ray s) :
    ∃ τ : ℝ → ℝ, τ s = f.time s ∧ ContDiffAt ℝ ω τ s ∧
      (∀ᶠ t in 𝓝 s, (Small.track (t,τ t)).2 = 0) ∧ τ =ᶠ[𝓝[<] s] f.time := by
  have he : Small.track (s,f.time s) = ray s :=
    (f.terminal (Ioc_subset_Icc_self hs)).trans (congrArg ray (sub_eq_zero.mp hz))
  have hn := (hit_pos (spos.trans hs.1)).ne'
  obtain ⟨τ,ht,hd,hh,hu⟩ := Section.implicit_time (f.track_smooth hγ h₀).snd
    (vel_snd (f.end_deriv hγ h₀)) hn
  refine ⟨τ,ht,hd,?_,?_⟩
  · filter_upwards [hh] with t h
    exact h.trans (congrArg Prod.snd he)
  have hm : Icc start b ∈ 𝓝[<] s :=
    mem_of_superset (Ico_mem_nhdsLT hs.1) fun _ h => ⟨h.1,h.2.le.trans hs.2⟩
  have hc : ContinuousWithinAt (fun t => (t,f.time t)) (Icc start b) s :=
    continuousWithinAt_id.prodMk (f.cont s (Ioc_subset_Icc_self hs))
  have hf : 𝓝[<] s ≤ 𝓝[Icc start b] s := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm)
  filter_upwards [((hc.eventually hu).filter_mono hf),hm] with t ht' ht''
  exact ht'.mp ((congrArg Prod.snd (f.terminal ht'')).trans (congrArg Prod.snd he).symm)

theorem local_slope (hs : s ∈ Ioc start b) (hz : f.disp s = 0)
    (hγ : PeriodicSolution song.field γ (f.time s)) (h₀ : γ 0 = ray s) :
    ∃ F : ℝ → ℝ, F s = 0 ∧ F =ᶠ[𝓝[<] s] f.disp ∧
      HasDerivAt F (exp (logMultiplier song.field γ (f.time s))-1) s := by
  obtain ⟨τ,hτ,hc,hgood,hleft⟩ := f.local_time hs hz hγ h₀
  let F := fun u => (Small.track (u,τ u)).1
  refine ⟨fun u => F u-u,?_,?_,?_⟩
  · change (Small.track (s,τ s)).1 - s = 0
    rw [hτ,show Small.track (s,f.time s) = ray (f.ret s) from f.terminal (Ioc_subset_Icc_self hs)]
    exact hz
  · filter_upwards [hleft,Ico_mem_nhdsLT hs.1] with t ht hh
    have hm : t ∈ Icc start b := ⟨hh.1,hh.2.le.trans hs.2⟩
    unfold F
    rw [ht,show Small.track (t,f.time t) = ray (f.ret t) from f.terminal hm]
    rfl
  let L := fderiv ℝ Small.track (s,f.time s)
  have hd : HasFDerivAt Small.track L (s,f.time s) :=
    ((f.track_smooth hγ h₀).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨w,he,hw⟩ := terminal_section hγ (Section.Timing.canonical hγ) (1,0)
  rw [h₀] at he hw
  have h₁ : L (1,0) = w := by
    have ha := ((hasDerivAt_id' (0:ℝ)).const_add s).prodMk (hasDerivAt_const 0 (f.time s))
    have hb : HasDerivAt (fun t => Small.track (s+t,f.time s)) (L (1,0)) 0 :=
      hd.comp_hasDerivAt_of_eq (0:ℝ) ha (by simp)
    apply hb.unique
    simpa only [Section.point_eq,Section.point,Small.track,Small.path,ray] using hw
  have h₂ : L (0,1) = song.field.eval (ray s) := by
    have hh : HasDerivAt (Small.path s) (L (0,1)) (f.time s) :=
      hd.comp_hasDerivAt_of_eq (f.time s)
        ((hasDerivAt_const (f.time s) s).prodMk (hasDerivAt_id' (f.time s))) rfl
    exact hh.unique (f.end_deriv hγ h₀)
  let d := deriv τ s
  have hd' : HasDerivAt τ d s := (hc.differentiableAt (by simp)).hasDerivAt
  have hj : HasDerivAt (fun t => Small.track (t,τ t)) (L (1,d)) s :=
    hd.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk hd') (by rw [hτ])
  let k := (L (1,d)).1
  have hk : HasDerivAt F k s := vel_fst hj
  have hh : HasDerivAt (fun t => Small.track (t,τ t)) (k,0) s := by
    apply (hk.prodMk (hasDerivAt_const s (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hgood] with t ht
    exact Prod.ext rfl ht
  have hl := hh.unique hj
  rw [show ((1,d) : Point) = (1,0) + d • ((0,1) : Point) by simp,
    map_add,map_smul,h₁,h₂] at hl
  have hcross := congrArg (cross (song.field.eval (ray s))) hl
  have heq : k = exp (logMultiplier song.field γ (f.time s)) := by
    apply mul_right_cancel₀ (hit_pos (spos.trans hs.1)).ne'
    simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hcross he
    linarith only [hcross,he]
  rw [← heq]
  exact hk.sub (hasDerivAt_id' s)

end Trip

end Charts.ReturnOrigin
end PositiveCycles
