/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.CollarLocal
import Mathlib.Algebra.Field.Periodic

/-! # Small transverse translations of a compact periodic orbit miss that orbit -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Collar

variable {f : Field} {C : Orbit} {γ : ℝ → Point} {T : ℝ} {N : Point → Point}

theorem no_collision (hg : PeriodicSolution f γ T) (hN : Continuous N)
    (hn : ∀ z ∈ range γ, cross (f.eval z) (N z) ≠ 0) (s t : ℝ) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, s, t),
      z.1 ≠ 0 → γ z.2.1 + z.1 • N (γ z.2.1) ≠ γ z.2.2 := by
  have hc := hg.continuous
  by_cases he : γ s = γ t
  · obtain ⟨U, hU, h⟩ := local_sep hg hN s (hn _ (mem_range_self s))
    have h₁ : Continuous (fun z : ℝ × ℝ × ℝ => z.2.1) := by fun_prop
    have h₂ : Continuous (fun z : ℝ × ℝ × ℝ => z.2.2+(s-t)) := by fun_prop
    filter_upwards [(h₁.tendsto (0,s,t)).eventually hU,
      (h₂.tendsto (0,s,t)).eventually (by simpa using hU : U ∈ 𝓝 (t+(s-t)))] with z hu hv hr
    exact fun e => h _ hu _ hv _ hr (e.trans (translate_time hg he z.2.2).symm)
  · have h₁ : Continuous (fun z : ℝ × ℝ × ℝ => γ z.2.1 + z.1 • N (γ z.2.1)) := by fun_prop
    have h₂ : Continuous (fun z : ℝ × ℝ × ℝ => γ z.2.2) := by fun_prop
    have h := (h₁.sub h₂).continuousAt (x := ((0:ℝ),s,t))
    filter_upwards [h.eventually_ne (y := 0) (by simpa using sub_ne_zero.mpr he)] with z hz _
    exact sub_ne_zero.mp hz

theorem uniform (hc : PeriodicOrbit f C) (hN : Continuous N)
    (hn : ∀ z ∈ C, cross (f.eval z) (N z) ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ C, z + r • N z ∉ C := by
  obtain ⟨γ, T, hg, rfl⟩ := hc
  obtain ⟨K, hK, he⟩ : ∃ K : Set ℝ, IsCompact K ∧ γ '' K = range γ :=
    ⟨_, isCompact_uIcc, hg.2.1.image_uIcc hg.1.ne' 0⟩
  have hh : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K ×ˢ K, r ≠ 0 → γ y.1 + r • N (γ y.1) ≠ γ y.2 :=
    (hK.prod hK).eventually_forall_of_forall_eventually fun y _ => no_collision hg hN hn y.1 y.2
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  rw [← he]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
  exact hr (s,t) ⟨hs,ht⟩ hr'.ne' heq.symm

theorem propagate {p q : Point} {S : Set Point} (h : IsPreconnected S)
    (hs : S ⊆ Cᶜ) (hp : p ∈ S) (hq : q ∈ S) (hi : Inside C p) : Inside C q := by
  refine ⟨hs hq, ?_⟩
  rw [← connectedComponentIn_eq (h.subset_connectedComponentIn hp hs hq)]
  exact hi.2

theorem side_constant (hc : PeriodicOrbit f C) (hN : Continuous N)
    {r : ℝ} (h : ∀ z ∈ C, z + r • N z ∉ C) {x y : Point} (hx : x ∈ C) (hy : y ∈ C)
    (hi : Inside C (x + r • N x)) : Inside C (y + r • N y) := by
  let g := fun z => z + r • N z
  have hg : Continuous g := by unfold g; fun_prop
  have hp : IsPreconnected C := by
    obtain ⟨γ, T, hh, rfl⟩ := hc
    exact isPreconnected_range hh.continuous
  exact propagate (hp.image g hg.continuousOn) (image_subset_iff.mpr fun _ hz => h _ hz)
    (mem_image_of_mem g hx) (mem_image_of_mem g hy) hi

end Collar
end PositiveCycles
