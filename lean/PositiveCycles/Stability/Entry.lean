/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Stability.Segments
public import PositiveCycles.SectionHit
import Mathlib.Tactic.Linarith

/-! # Uniform return segments and entry from an open neighborhood -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Stability

open Section LocalFlow Examples
open scoped ContDiff

variable {f : Field} {γ : ℝ → Point} {T t r : ℝ} {U : Set Point}

theorem Traversal.steps (h : Traversal f γ T) (hn : logMultiplier f γ T < 0)
    (ho : IsOpen U) (hu : range γ ⊆ U) :
    ∃ r q, Steps f (γ 0) U r q (T/2) := by
  obtain ⟨τ,ht⟩ := select_time h.orbit h.down
  obtain ⟨q,hq,hc⟩ := h.contracts ht hn
  obtain ⟨_,_,hh⟩ := ht.passes h.orbit h.least ho hu
  have hp := half_pos h.orbit.1
  have hl := ht.smooth.continuousAt.tendsto
  rw [ht.base] at hl
  have he : ∀ᶠ s in 𝓝 (0:ℝ), ∃ u b, |u| ≤ q * |s| ∧ T/2 ≤ b ∧
      Reaches f (point (γ 0) s) (point (γ 0) u) U b := by
    have ha := along_section f
    filter_upwards [hc,ha.eventually hh,ha.eventually (ht.solves h.orbit),
      ha.eventually ht.endpoint,ha.eventually (hl.eventually
      (lt_mem_nhds (half_lt_self h.orbit.1)))] with s hs hi hsol hend hb
    refine ⟨sectionMap f γ τ s,τ (f.coeffs,s),hs,le_of_lt hb,hsol.1,hend,?_⟩
    intro t ht'
    refine ⟨⟨flow f (point (γ 0) s),(Arc.positive ht'.1).mpr ⟨hsol.2.1,?_⟩⟩,hi.1 t ht'⟩
    exact fun u hu' => hsol.2.2 u ⟨hu'.1,hu'.2.trans ht'.2⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,q,hr,hq,hp,fun s hs => hsub (by simpa [Metric.mem_ball,Real.dist_eq] using hs)⟩

/-- The initial arc to the section must also stay inside the prescribed set. -/
theorem near_entry (h : PeriodicSolution f γ T) (ht : 0 < t)
    (htr : (f.eval (γ t)).2 ≠ 0) (hr : 0 < r) (ho : IsOpen U) (hu : range γ ⊆ U) :
    ∀ᶠ y in 𝓝 (γ 0), ∃ s b, |s| < r ∧ Reaches f y (point (γ t) s) U b := by
  let F := fun q : Point × ℝ => flow f q.1 q.2
  let ι := fun q : Point × ℝ => (f.coeffs,q.1,q.2)
  have hi : ContDiff ℝ ω ι := by unfold ι; fun_prop
  have hd : ContDiffAt ℝ ω F (γ 0,t) :=
    (propagated h t ht.le).1.comp _ hi.contDiffAt
  have he : HasDerivAt (fun u => (F (γ 0,u)).2) (f.eval (γ t)).2 t := by
    simpa only [F,reference h] using vel_snd (h.2.2.1 t)
  obtain ⟨τ,hτ,hs,hh,_⟩ := implicit_time hd.snd he htr
  have hf : ContinuousAt F (γ 0,τ (γ 0)) := by rw [hτ]; exact hd.continuousAt
  have hc : ContinuousAt (fun y => F (y,τ y)) (γ 0) :=
    hf.tendsto.comp (continuousAt_id.tendsto.prodMk_nhds hs.continuousAt.tendsto)
  have hs' : Tendsto (fun y => |(F (y,τ y)).1 - (γ t).1|) (𝓝 (γ 0))
      (𝓝 |(F (γ 0,τ (γ 0))).1 - (γ t).1|) :=
    (hc.fst.sub (continuousAt_const (y := (γ t).1))).abs.tendsto
  have h₀ : F (γ 0,t) = γ t := reference h t
  simp only [hτ,h₀,sub_self,abs_zero] at hs'
  have hstay : ∀ᶠ y in 𝓝 (γ 0), ∀ u ∈ Icc 0 (τ y), InAt f y U u := by
    apply moving_interval (P := fun y u => InAt f y U u) hs.continuousAt hτ ht
    intro u hu'
    have ha := propagated h u hu'.1
    have hv : ContinuousAt F (γ 0,u) := (ha.1.comp _ hi.contDiffAt).continuousAt
    exact ((hi.continuous.tendsto (γ 0,u)).eventually ha.2).and
      (hv.eventually (ho.mem_nhds (by simp only [F,reference h]; exact hu (mem_range_self _))))
  have hb := hs.continuousAt.tendsto
  rw [hτ] at hb
  filter_upwards [hh,hs'.eventually (gt_mem_nhds hr),hb.eventually (lt_mem_nhds ht),hstay]
    with y hy hy' hb' hm
  refine ⟨(F (y,τ y)).1 - (γ t).1,τ y,hy',hb',Prod.ext ?_ ?_,hm⟩
  · exact (add_sub_cancel _ _).symm
  · change (F (y,τ y)).2 = (γ t).2
    exact hy.trans (congrArg Prod.snd h₀)

theorem Traversal.entry (h : Traversal f γ T) (hr : 0 < r)
    (ho : IsOpen U) (hu : range γ ⊆ U) :
    ∃ V : Set Point, IsOpen V ∧ range γ ⊆ V ∧
      ∀ y ∈ V, ∃ s b, |s| < r ∧ Reaches f y (point (γ 0) s) U b := by
  let hits := {y | ∃ s b, |s| < r ∧ Reaches f y (point (γ 0) s) U b}
  refine ⟨interior hits,isOpen_interior,?_,fun y hy => (show y ∈ hits from interior_subset hy)⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (a/T)
  obtain ⟨hs,he⟩ := shifted h.orbit a
  have ht : 0 < n*T-a := sub_pos.mpr ((div_lt_iff₀ h.orbit.1).mp hn)
  have hp : γ (n*T-a+a) = γ 0 := by
    rw [sub_add_cancel]
    simpa using h.orbit.2.1.nat_mul n 0
  have htr : (f.eval (γ (n*T-a+a))).2 ≠ 0 := by rw [hp]; exact h.down.ne
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ y in 𝓝 (γ a), ∃ s b, |s| < r ∧ Reaches f y (point (γ 0) s) U b
  simpa only [zero_add,hp] using
    near_entry hs ht htr hr ho (he.subset.trans hu)

end Stability
end PositiveCycles
