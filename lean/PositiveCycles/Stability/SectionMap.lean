/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Stability.Periods
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # The derivative at a first return and a local contraction estimate -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Stability

open Section LocalFlow Examples

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {τ : Params → ℝ}

def sectionMap (f : Field) (γ : ℝ → Point) (τ : Params → ℝ) (s : ℝ) :=
  result (γ 0) τ (f.coeffs,s)

theorem along_section (f : Field) :
    Tendsto (fun s => (f.coeffs,s)) (𝓝 (0:ℝ)) (𝓝 (start f)) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

theorem Traversal.first (h : Traversal f γ T) (ht : Timing f γ T τ)
    (hne : Real.exp (logMultiplier f γ T) ≠ 1) :
    FirstReturn f (range γ) (sectionMap f γ τ) (Real.exp (logMultiplier f γ T)) := by
  have hd := ht.section_derivative h.orbit h.down
  refine ⟨γ,T,h.orbit,rfl,h.least,h.down,rfl,ht.fixed h.orbit,hd,
    hd.sub (hasDerivAt_id' _),sub_ne_zero.mpr hne,?_⟩
  obtain ⟨R,hR,hh⟩ := ht.first_hits h.orbit h.least isOpen_univ (subset_univ _)
  refine ⟨R,hR,?_⟩
  simpa only [sectionMap,ofCoeffs_coeffs] using (along_section f).eventually hh

theorem contracts {P : ℝ → ℝ} {d : ℝ} (h : HasDerivAt P d 0)
    (hz : P 0 = 0) (hd : d ∈ Ioo 0 1) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ᶠ s in 𝓝 (0:ℝ), |P s| ≤ q * |s| := by
  obtain ⟨q,hq,hq'⟩ := exists_between hd.2
  have hm := h.tendsto_slope.abs.eventually
    (gt_mem_nhds (show |d| < q by rwa [abs_of_pos hd.1]))
  refine ⟨q,⟨hd.1.trans hq,hq'⟩,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hm] with s hs
  by_cases he : s = 0
  · simp [he,hz]
  have hb : |slope P 0 s| < q := hs he
  rw [slope_def_field,hz,sub_zero,sub_zero,abs_div] at hb
  exact ((div_lt_iff₀ (abs_pos.mpr he)).mp hb).le

theorem Traversal.contracts (h : Traversal f γ T) (ht : Timing f γ T τ)
    (hn : logMultiplier f γ T < 0) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ᶠ s in 𝓝 (0:ℝ), |sectionMap f γ τ s| ≤ q * |s| :=
  Stability.contracts (ht.section_derivative h.orbit h.down) (ht.fixed h.orbit)
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr hn⟩

end Stability
end PositiveCycles
