/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Multiplier
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # A compact backward trapping region with nonzero angular velocity -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter Topology

def E (z : Point) := energy (toLocal z).1 (toLocal z).2
def ρ (z : Point) := rSq (toLocal z).1 (toLocal z).2
def K : Set Point := {z | Annulus z}

theorem continuous_E : Continuous E := by unfold E energy rSq toLocal; fun_prop
theorem continuous_ρ : Continuous ρ := by unfold ρ rSq toLocal; fun_prop

theorem compact_K : IsCompact K := by
  have closed : IsClosed K :=
    (isClosed_le continuous_const continuous_E).inter
      ((isClosed_le continuous_E continuous_const).inter (isClosed_le continuous_ρ continuous_const))
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) 3 ×ˢ Icc (0:ℝ) 5)) closed
  intro z hz
  obtain ⟨hx,hy⟩ := annulus_coords hz
  rw [abs_le] at hx hy
  unfold R at hx hy
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem nonempty_K : K.Nonempty := by
  have h0 : energy 0 0 < μ/32 := by norm_num [energy,rSq,μ]
  have hR := rim_energy R 0 (by simp [rSq])
  have hc : Continuous (fun t => energy t 0) := by unfold energy rSq; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc R_pos.le hc.continuousOn
    (show μ/32 ∈ Icc (energy 0 0) (energy R 0) from ⟨h0.le,by linarith [mu_pos]⟩)
  refine ⟨fromLocal (t,0),?_⟩
  change Annulus (fromLocal (t,0))
  rw [Annulus,local_right]
  exact ⟨he.ge,by change energy t 0 ≤ μ/16; linarith [mu_pos],
    by simpa [rSq] using pow_le_pow_left₀ ht.1 ht.2 2⟩

theorem no_zero (z : Point) (h : z ∈ K) : ¬ Equilibrium baseField z := by
  intro hz
  have huv : AnnulusUV (toLocal z).1 (toLocal z).2 := h
  have he := (estimates _ _ huv.pos huv.2.2).2.2.2
  obtain ⟨h₁,h₂⟩ := local_equations z
  rw [show baseField.eval z = 0 from hz] at h₁ h₂
  rw [angularNumerator,← h₁,← h₂] at he
  simp only [Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero] at he
  linarith [huv.pos]

theorem strict_rim {z : Point} (h : z ∈ K) : ρ z < R^2 := by
  have hh : Annulus z := h
  exact lt_of_le_of_ne hh.2.2 (fun he => (rim_energy _ _ he).not_ge hh.2.1)

theorem strict_interior {z : Point} (h₁ : μ/32 < E z) (h₂ : E z < μ/16)
    (h₃ : ρ z < R^2) : z ∈ interior K := by
  let S := {x | μ/32 < E x} ∩ ({x | E x < μ/16} ∩ {x | ρ x < R^2})
  have hop : IsOpen S := (isOpen_lt continuous_const continuous_E).inter
    ((isOpen_lt continuous_E continuous_const).inter (isOpen_lt continuous_ρ continuous_const))
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hop.mem_nhds
    (show z ∈ S from ⟨h₁,h₂,h₃⟩)) (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩))

theorem positive_right {f : ℝ → ℝ} {r : ℝ} (h : HasDerivAt f r 0)
    (h₀ : 0 ≤ f 0) (hp : f 0 = 0 → 0 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  rcases h₀.eq_or_lt with he|he
  · filter_upwards [h.tendsto_slope_zero_right.eventually (lt_mem_nhds (hp he.symm)),
      self_mem_nhdsWithin] with t ht ht₀
    change 0 < t⁻¹ • (f (0 + t) - f 0) at ht
    rw [zero_add, ← he,sub_zero,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (show 0 < t from ht₀).le)
  · exact (h.continuousAt.eventually (lt_mem_nhds he)).filter_mono nhdsWithin_le_nhds

theorem entering {γ : ℝ → Point} (hz : γ 0 ∈ K)
    (h : HasDerivAt γ (-baseField.eval (γ 0)) 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), γ t ∈ interior K := by
  obtain ⟨hu,hv⟩ := local_derivatives h
  have hE : HasDerivAt (E ∘ γ) (-energyRate (toLocal (γ 0)).1 (toLocal (γ 0)).2) 0 := by
    rw [energyRate, energy_direction,← (local_equations (γ 0)).1,← (local_equations (γ 0)).2]
    convert energy_motion hu hv using 1
    · rfl
    simp only [Prod.fst_neg,Prod.snd_neg]
    ring
  have h₁ := positive_right (hE.sub_const (μ/32)) (sub_nonneg.mpr hz.1)
    (fun he => neg_pos.mpr (inner_rate _ _ hz.2.2 (sub_eq_zero.mp he)))
  have h₂ := positive_right (hE.const_sub (μ/16)) (sub_nonneg.mpr hz.2.1)
    (fun he => by rw [neg_neg]; exact outer_rate _ _ hz.2.2 (sub_eq_zero.mp he).symm)
  have h₃ : ∀ᶠ t in 𝓝[>] (0:ℝ), ρ (γ t) < R^2 :=
    (((continuous_ρ.continuousAt.comp h.continuousAt).eventually
      (gt_mem_nhds (strict_rim hz)))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h₁,h₂,h₃] with t h₁ h₂ h₃
  exact strict_interior (sub_pos.mp h₁) (sub_pos.mp h₂) h₃

theorem first_orbit (pb : BackwardTrapping) :
    ∃ S : Orbit, PeriodicOrbit baseField S ∧ S ⊆ K := by
  apply pb _ _ compact_K nonempty_K no_zero
  intro z hz γ hγ hd
  subst z
  apply entering _ hd
  exact (frontier_subset_closure.trans_eq compact_K.isClosed.closure_eq) hz

theorem first_repelling (pb : BackwardTrapping) (iso : MultiplierIsolation) :
    ∃ S : Orbit, Repelling baseField S ∧ S ⊆ K := by
  obtain ⟨S,⟨γ,T,hγ,rfl⟩,hs⟩ := first_orbit pb
  have hp := multiplier_pos hγ (fun t => hs (mem_range_self t))
  exact ⟨_,⟨iso _ _ _ hγ hp.ne',γ,T,hγ,rfl,hp⟩,hs⟩

end PositiveCycles.Examples
