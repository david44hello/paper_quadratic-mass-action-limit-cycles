/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Shifted.Definitions
import Mathlib.Tactic.Linarith

/-! # A common neighborhood of the original crossing -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Shifted

open SignChange

variable {f : Field} {p : Point} {C U : Orbit} {W : ReturnWindow f C p U}

theorem near (hw : Controlled W) :
    ∀ᶠ y : Field × ℝ in 𝓝 (f,0), Near W y.1 y.2 := by
  have hc : Continuous (fun z : Field × ℝ => z.1.eval (SectionPoint W.x W.v z.2)) :=
    joint_field.comp (continuous_fst.prodMk (by fun_prop))
  have he : Continuous (fun z : Field × ℝ =>
      cross (z.1.eval (SectionPoint W.x W.v z.2)) W.v) :=
    (hc.fst.mul continuous_const).sub (hc.snd.mul continuous_const)
  have ht := (he.continuousAt (x := (f,0))).eventually_ne (by
    simp only [SectionPoint,zero_smul,add_zero]
    exact W.transverse.ne')
  have hf : Tendsto (@Prod.fst Field ℝ) (𝓝 (f,0)) (𝓝 f) := continuousAt_fst
  have hs : Tendsto (@Prod.snd Field ℝ) (𝓝 (f,0)) (𝓝 (0:ℝ)) := continuousAt_snd
  have hr : ∀ᶠ g in 𝓝 f, Returns W g W.r :=
    W.returns.mono fun _ h => ⟨h.1,h.2.1⟩
  filter_upwards [hf.eventually W.continuous,ht,hf.eventually (eventually_eventually_nhds.mpr hr),
    hs.eventually (Ioo_mem_nhds (neg_neg_of_pos W.positive) W.positive),
    eventually_eventually_nhds.mpr (hw.2 univ isOpen_univ (subset_univ _))]
    with y hy hne hret hm hh
  exact ⟨hm,hne,hy,hret,hh⟩

theorem rectangle (hw : Controlled W) :
    ∃ δ ∈ Ioo (0:ℝ) W.r, ∀ᶠ g in 𝓝 f, ∀ s ∈ Ioo (-δ) δ, Near W g s := by
  obtain ⟨G,hG,I,hI,hsub⟩ := mem_nhds_prod_iff.mp (near hw)
  obtain ⟨b,hb,hh⟩ := Metric.mem_nhds_iff.mp hI
  obtain ⟨δ,hδ,hs⟩ := exists_between (lt_min hb W.positive)
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hs
  refine ⟨δ,⟨hδ,hr⟩,?_⟩
  filter_upwards [hG] with g hg
  intro s hm
  have hi : s ∈ I := hh (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_lt.mpr hm).trans hl)
  exact hsub (a := (g,s)) ⟨hg,hi⟩

end Shifted
end PositiveCycles
