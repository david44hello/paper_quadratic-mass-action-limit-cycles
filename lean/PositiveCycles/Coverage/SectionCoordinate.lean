/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SectionPass
import Mathlib.Tactic.LinearCombination

/-! # Signed displacement along a straight transversal

Project the terminal point onto the section along the original velocity.
The projection is constant in the direction of this velocity.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Transversal

open LocalFlow
open scoped ContDiff

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {v : Point} {τ : Coords → ℝ}

def endpoint (x : Point) (τ : Coords → ℝ) (y : Coords) := position x (y,τ y)

def displacement (f : Field) (x v : Point) (τ : Coords → ℝ) (g : Field) :=
  cross (f.eval x) (endpoint x τ g.coeffs - x) / cross (f.eval x) v

private theorem project {a u : Point} (hv : cross a v ≠ 0) (hu : cross u v = 0) :
    u = (cross a u / cross a v) • v := by
  apply smul_right_injective Point hv
  simp only [smul_smul,mul_div_cancel₀ _ hv]
  simp only [cross] at hu ⊢
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination a.1 * hu
  · linear_combination a.2 * hu

namespace Hit

theorem landed (ht : Hit f γ T v τ) (hv : cross (f.eval (γ 0)) v ≠ 0) :
    ∀ᶠ g in 𝓝 f, endpoint (γ 0) τ g.coeffs =
      SectionPoint (γ 0) v (displacement f (γ 0) v τ g) := by
  filter_upwards [(coeffs_continuous.tendsto f).eventually ht.onLine] with g hg
  have hu : cross (endpoint (γ 0) τ g.coeffs - γ 0) v = 0 := hg
  exact sub_eq_iff_eq_add'.mp (project hv hu)

theorem fixed (ht : Hit f γ T v τ) (h : PeriodicSolution f γ T) :
    displacement f (γ 0) v τ f = 0 := by
  have he : γ T = γ 0 := by simpa using h.2.1 0
  simp [displacement,endpoint,ht.base,reference_position h,he,cross]

theorem continuous (ht : Hit f γ T v τ) (h : PeriodicSolution f γ T) :
    ContinuousAt (displacement f (γ 0) v τ) f := by
  have he : ContinuousAt (endpoint (γ 0) τ) f.coeffs := by
    have hh : ContinuousAt (position (γ 0)) (f.coeffs, τ f.coeffs) := by
      rw [ht.base]
      exact (smooth_position h h.1.le).continuousAt
    exact hh.comp (f := fun y => (y,τ y)) (continuousAt_id.prodMk ht.smooth.continuousAt)
  have hy : ContinuousAt (fun g => endpoint (γ 0) τ g.coeffs) f :=
    he.comp coeffs_continuous.continuousAt
  unfold displacement cross
  fun_prop

theorem first (ht : Hit f γ T v τ) (h : PeriodicSolution f γ T)
    (hs : ∀ t ∈ Ioo 0 T, γ t ≠ γ 0) (hv : cross (f.eval (γ 0)) v ≠ 0) :
    ∃ R > (0:ℝ), ∀ᶠ g in 𝓝 f,
      FirstReturn g (γ 0) v R 0 (displacement f (γ 0) v τ g) := by
  obtain ⟨R,hR,hpass⟩ := ht.passes h hs
  obtain ⟨δ,hδ,hsol⟩ := uniform_interval h
  have hm : Tendsto (fun g : Field => (g,γ 0)) (𝓝 f) (𝓝 (f,γ 0)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have hc := (ht.continuous h).abs.tendsto
  rw [ht.fixed h,abs_zero] at hc
  have ht' := ht.smooth.continuousAt.tendsto
  rw [ht.base] at ht'
  have hy := coeffs_continuous.tendsto f
  refine ⟨R,hR,?_⟩
  filter_upwards [hm.eventually hsol, hy.eventually hpass, ht.landed hv,
    hc.eventually (gt_mem_nhds hR), (ht'.comp hy).eventually
      (Ioo_mem_nhds h.1 (lt_add_of_pos_right T hδ))] with g hg hp he hb hi
  refine ⟨τ g.coeffs,flow g (γ 0),hi.1,?_,?_,?_,?_,hp⟩
  · simpa [SectionPoint] using hg.1
  · rw [zero_add]; exact he
  · rwa [zero_add]
  · exact fun t hmem => hg.2 t ⟨(neg_neg_of_pos hδ).trans_le hmem.1,hmem.2.trans_lt hi.2⟩

end Hit
end Transversal

end Coverage
end PositiveCycles
