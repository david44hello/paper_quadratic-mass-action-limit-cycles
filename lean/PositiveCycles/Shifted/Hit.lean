/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Shifted.Definitions
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Transverse entry in the original section direction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Shifted

open LocalFlow Section Examples.ChordZero
open scoped ContDiff

def track (x v : Point) (q : Params × ℝ) :=
  flow (ofCoeffs q.1.1) (SectionPoint x v q.1.2) q.2

def coord (x v y : Point) :=
  (Slices.axis (line x v) x - Slices.axis (line x v) y)/(v.1^2+v.2^2)

theorem coord_point {v : Point} (hv : v ≠ 0) (x : Point) (s : ℝ) :
    coord x v (SectionPoint x v s) = s := by
  rw [coord,SectionPoint,axis_offset,mul_div_cancel_right₀ _ (length_pos hv).ne']

variable {g : Field} {x v : Point} {γ : ℝ → Point} {s T r : ℝ} {V : Orbit}

theorem track_base (h : PeriodicSolution g γ T) (he : SectionPoint x v s = γ 0) (t : ℝ) :
    track x v ((g.coeffs,s),t) = γ t := by
  simp only [track,ofCoeffs_coeffs,he,reference h]

theorem track_smooth (h : PeriodicSolution g γ T) (he : SectionPoint x v s = γ 0)
    (t : ℝ) (ht : 0 ≤ t) : ContDiffAt ℝ ω (track x v) ((g.coeffs,s),t) := by
  let ι := fun a : Params × ℝ => (a.1.1,SectionPoint x v a.1.2,a.2)
  have hc : ContDiff ℝ ω ι := by unfold ι SectionPoint; fun_prop
  have hd : ContDiffAt ℝ ω (flowMap flow) (ι ((g.coeffs,s),t)) := by
    simp only [ι,he]
    exact (propagated h t ht).1
  exact hd.comp _ hc.contDiffAt

theorem hits (h : PeriodicSolution g γ T) (he : SectionPoint x v s = γ 0)
    (hn : cross (g.eval (SectionPoint x v s)) v ≠ 0) (hs : s ∈ Ioo (-r) r)
    (ho : IsOpen V) (hv : range γ ⊆ V) :
    ∀ᶠ y : Field × ℝ in 𝓝 (g,s), Hit x v r y.2 y.1 V := by
  have hne : v ≠ 0 := by intro hz; apply hn; simp [hz,cross]
  have ht : γ T = γ 0 := by simpa using h.2.1 0
  let z : Params := (g.coeffs,s)
  let L := line x v
  let F := fun a => L.eval (track x v a)
  have hf : ContDiffAt ℝ ω F (z,T) := by
    have hc : ContDiff ℝ ω L.eval := by unfold Line.eval Line.linear; fun_prop
    exact hc.contDiffAt.comp _ (track_smooth h he T h.1.le)
  have hd : HasDerivAt (fun t => F (z,t)) (L.linear (g.eval (γ T))) T := by
    simp only [F,z,track_base h he]
    exact L.derivative (h.2.2.1 T)
  have htr : L.linear (g.eval (γ T)) ≠ 0 := by
    rw [ht,← he,show ∀ w, L.linear w = cross w v by
      intro w; simp only [L,line,Line.linear,cross]; ring]
    exact hn
  obtain ⟨τ,hτ,hsm,hh,_⟩ := implicit_time hf hd htr
  have hzero : F (z,T) = 0 := by
    simp only [F,z,track_base h he,ht,← he]
    exact on_line _ _ _
  have hc : ContinuousAt (track x v) (z,τ z) := by
    rw [hτ]
    exact (track_smooth h he T h.1.le).continuousAt
  have hg : ContinuousAt (fun q => track x v (q,τ q)) z :=
    hc.tendsto.comp (continuousAt_id.tendsto.prodMk_nhds hsm.continuousAt.tendsto)
  have hu : Continuous (coord x v) := by unfold coord Slices.axis; fun_prop
  have hb : ∀ᶠ q in 𝓝 z, coord x v (track x v (q,τ q)) ∈ Ioo (-r) r := by
    apply (hu.continuousAt.comp hg).eventually
    apply isOpen_Ioo.mem_nhds
    simp only [Function.comp_apply,hτ,z,track_base h he,ht,← he,coord_point hne]
    exact hs
  have hl : ∀ᶠ q in 𝓝 z, ∀ t ∈ Icc 0 (τ q), track x v (q,t) ∈ V := by
    apply moving_interval (P := fun q t => track x v (q,t) ∈ V) hsm.continuousAt hτ h.1
    intro t htm
    exact (track_smooth h he t htm.1).continuousAt.eventually
      (ho.mem_nhds (by rw [track_base h he]; exact hv (mem_range_self _)))
  have hp := hsm.continuousAt.tendsto
  rw [hτ] at hp
  have hi : Tendsto (fun y : Field × ℝ => (y.1.coeffs,y.2)) (𝓝 (g,s)) (𝓝 z) :=
    ((coeffs_continuous.comp continuous_fst).prodMk continuous_snd).tendsto _
  filter_upwards [hi.eventually hh,hi.eventually hb,hi.eventually hl,
    hi.eventually (hp.eventually (lt_mem_nhds h.1))] with y hy hm hsub hpos
  let q := (y.1.coeffs,y.2)
  refine ⟨τ q,hpos,fun _ h' => hsub _ h',?_⟩
  obtain ⟨t,heq⟩ := along_line (p := x) (z := track x v (q,τ q)) hne (hy.trans hzero)
  change coord x v (track x v (q,τ q)) ∈ Ioo (-r) r at hm
  change track x v (q,τ q) = SectionPoint x v t at heq
  rw [heq,coord_point hne] at hm
  exact ⟨t,hm,heq⟩

end Shifted
end PositiveCycles
