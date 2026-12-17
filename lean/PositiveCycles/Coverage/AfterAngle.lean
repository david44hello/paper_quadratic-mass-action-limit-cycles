/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Continue

/-! # Choosing the angle after the return windows

First fix a radius that allows a fresh pair of endpoints around
a sign-changing zero. Then select small angles. The original enclosed
points are still equilibria of the rotated field.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open SignChange Shifted

variable {f g : Field} {p q : Point} {C D E U A : Orbit} {W : ReturnWindow f C p U}

theorem at_rotated {θ s : ℝ} (hc : C ∈ Nest f p)
    (hr : Realizes W (rotated θ f) univ s A) :
    A ∈ Nest (rotated θ f) p :=
  ⟨hr.1, (rotated_equilibrium θ f p).mpr hc.2.1, hr.2.2.1⟩

theorem keep_single (hc : C ∈ Nest f p) (hw : Controlled W) (hz : Changes (W.D f) 0) :
    ∀ᶠ θ in 𝓝 (0:ℝ), ∃ A ∈ Nest (rotated θ f) p, Continuing (rotated θ f) A := by
  obtain ⟨δ,hδ,hs⟩ := Shifted.uniform hw
  obtain ⟨r,hr,_,he⟩ := persists hw hz isOpen_univ (subset_univ C) δ hδ.1
  filter_upwards [(angle_limit f).eventually (he.and hs)] with θ h
  obtain ⟨_,_,s,hsm,hz',A,hA⟩ := h.1
  have hrd := (lt_min_iff.mp hr.2).1.le
  have hd := Ioo_subset_Ioo (neg_le_neg hrd) hrd hsm
  have hm := Ioo_subset_Ioo (neg_le_neg hδ.2.le) hδ.2.le hd
  exact ⟨A, at_rotated hc hA, f,p,C,_,W,s,hm,hz',hA,h.2 _ hd hz' _ hA⟩

theorem keep_pair (hc : C ∈ Nest f p) (hw : Controlled W) (hz : Semi (W.D f) 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ A ∈ Nest (rotated (σ*t) f) p, ∃ B ∈ Nest (rotated (σ*t) f) p,
        A ≠ B ∧ Continuing (rotated (σ*t) f) A ∧ Continuing (rotated (σ*t) f) B := by
  obtain ⟨δ,hδ,hs⟩ := Shifted.uniform hw
  obtain ⟨σ,hσ,h⟩ := angle_splits hc.1 hw hz isOpen_univ (subset_univ C) hδ.1
  refine ⟨σ,hσ,?_⟩
  filter_upwards [h,(turned_near σ f).eventually hs] with t ht hu
  obtain ⟨s,hsm,r,hrm,hz',hy,A,B,hne,hA,hB⟩ := ht
  have hsd : s ∈ Ioo (-δ) δ := ⟨hsm.1,hsm.2.trans hδ.1⟩
  have hrd : r ∈ Ioo (-δ) δ := ⟨(neg_neg_of_pos hδ.1).trans hrm.1,hrm.2⟩
  have hin := Ioo_subset_Ioo (neg_le_neg hδ.2.le) hδ.2.le
  exact ⟨A,at_rotated hc hA,B,at_rotated hc hB,hne,
    ⟨f,p,C,U,W,s,hin hsd,hz',hA,hu _ hsd hz' _ hA⟩,
    ⟨f,p,C,U,W,r,hin hrd,hy,hB,hu _ hrd hy _ hB⟩⟩

theorem assemble (hpq : p ≠ q) (hc : C ∈ Nest f p) (hd : D ∈ Nest f p)
    (hcd : C ≠ D) (he : E ∈ Nest f q) : Configuration f C D E :=
  ⟨hc.1, hd.1, he.1, nested hc hd hcd, (separate_iff hc he).mpr hpq,
    (separate_iff hd he).mpr hpq⟩

theorem split_triple (hpq : p ≠ q) (hc : C ∈ Nest f p) (hw : Controlled W)
    (hz : Semi (W.D f) 0)
    (he : ∀ᶠ θ in 𝓝 (0:ℝ), ∃ A ∈ Nest (rotated θ f) q, Continuing (rotated θ f) A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, |θ| < ε ∧ ∃ A B F, Configuration (rotated θ f) A B F ∧
      Continuing (rotated θ f) A ∧ Continuing (rotated θ f) B ∧ Continuing (rotated θ f) F := by
  obtain ⟨σ,_,h⟩ := keep_pair hc hw hz
  have hθ : Tendsto (fun t => σ*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hmul : Continuous (fun t : ℝ => σ*t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hmul.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hsmall : ∀ᶠ θ in 𝓝 (0:ℝ), |θ| < ε :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨t,⟨A,ha,B,hb,hab,hA,hB⟩,⟨F,hf,hF⟩,ht⟩ :=
    (h.and (hθ.eventually (he.and hsmall))).exists
  exact ⟨σ*t,ht,A,B,F,assemble hpq ha hb hab hf,hA,hB,hF⟩

end Coverage
end PositiveCycles
