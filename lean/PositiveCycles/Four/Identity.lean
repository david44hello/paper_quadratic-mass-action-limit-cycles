/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Flat
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue

/-! # The exceptional identity extends from a projected interval to the full band -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open scoped ContDiff

theorem nonempty_interior {I : Set ℝ} {a b : ℝ}
    (hi : IsPreconnected I) (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) :
    (interior I).Nonempty := by
  obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x ∈ I, ∃ y ∈ I, x < y := by
    rcases hne.lt_or_gt with h|h
    · exact ⟨a,ha,b,hb,h⟩
    · exact ⟨b,hb,a,ha,h⟩
  obtain ⟨t,ht,ht'⟩ := exists_between hxy
  exact ⟨t,mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioo_mem_nhds ht ht')
    (Ioo_subset_Icc_self.trans (hi.Icc_subset hx hy)))⟩

theorem Form.test_analytic (m : Form) (c : ℝ) : AnalyticOnNhd ℝ (m.test c) univ := by
  apply ContDiff.analyticOnNhd
  unfold test D N B B' A A' C J
  fun_prop

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

variable {S : Orbit} {c : ℝ}

theorem test_identically_zero (h : Band m p l r) (hs : S ∈ Nest m.field p)
    (hi : proj S ⊆ Ioo l r) (hn : ¬ BothSigns (m.test c) (proj S)) :
    m.test c = fun _ => 0 := by
  have hh := h.flat_of_missing_sign hs hi hn
  obtain ⟨a,ha,hne⟩ := proj_nontrivial hs h.off
  obtain ⟨x,hx⟩ := nonempty_interior (proj_connected hs h.off) ha (focus_mem hs h.off) hne
  apply (m.test_analytic c).eq_of_eventuallyEq analyticOnNhd_const (z₀ := x)
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  have hf : HasDerivAt (m.drift p c) 0 y := by
    apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
    exact hh w hw
  have hb := hi (interior_subset hy)
  exact (div_eq_zero_iff.mp ((h.drift_deriv c hb).unique hf)).resolve_right (h.den_ne hb)

theorem all_flat (h : Band m p l r) (ht : m.test c = fun _ => 0) :
    ∀ x ∈ Ioo l r, m.drift p c x = 0 := by
  have hd (x) (hx : x ∈ Ioo l r) : HasDerivAt (m.drift p c) 0 x := by
    simpa only [ht,zero_div] using h.drift_deriv c hx
  have he : EqOn (m.drift p c) (fun _ => 0) (Ioo l r) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) _ h.mem (h.drift_base c)
    intro x hx
    exact (hd x hx).deriv.trans (hasDerivAt_const x (0:ℝ)).deriv.symm
  exact fun _ hx => he hx

end Band

end Four
end PositiveCycles
