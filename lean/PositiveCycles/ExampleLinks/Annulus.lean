/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Enclose
public import PositiveCycles.Examples.BaseCycles
public import PositiveCycles.Examples.FluxForm
public import PositiveCycles.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Backward trapping, vanishing flux and the full radial bands -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Examples LocalFlow

theorem backward_trap (z : Point) (h : z ∈ K) (t : ℝ) (ht : 0 ≤ t) :
    ExistsAt (reverseField baseField) z t ∧ flow (reverseField baseField) z t ∈ K := by
  have hi : Turn.Inward (reverseField baseField).eval K := by
    intro γ hz hd
    rw [reverse_eval] at hd
    exact (entering hz hd).mono fun _ hu => interior_subset hu
  obtain ⟨γ,hγ⟩ := Turn.exists_segment (reverseField baseField).smooth compact_K hi h t
  have ha := (Arc.positive ht).mpr hγ
  exact ⟨⟨γ,ha⟩,ha.value.symm ▸ hγ.stays compact_K hi h (right_mem_Icc.mpr ht)⟩

theorem period_flux {γ : ℝ → Point} {T : ℝ} (h : PeriodicSolution baseField γ T) :
    (∫ t in (0:ℝ)..T, Examples.correction (γ t)) = 0 ∧
    (∀ t, Flux.form (γ t) (deriv γ t) = 0) ∧
    (∫ t in (0:ℝ)..T, Flux.form (γ t) (deriv γ t)) = 0 := by
  have hf (t) : Flux.form (γ t) (deriv γ t) = 0 := by
    rw [(h.2.2.1 t).deriv]
    simp [Flux.form,cross,mul_comm]
  refine ⟨?_,hf,by simp [hf]⟩
  have hc := h.continuous
  have hd : Continuous (fun s => Examples.correction (γ s)) := by
    unfold Examples.correction toLocal du dv
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := potential ∘ γ)
    (fun s _ => potential_deriv (h.2.2.1 s)) (hd.intervalIntegrable _ _)]
  have he : γ T = γ 0 := by simpa using h.2.1 0
  simp [he]

def band (z : Point) : Prop :=
  17/10^8 < Real.sqrt (rSq (z.1-1) (2*z.1-z.2)) ∧
  Real.sqrt (rSq (z.1-1) (2*z.1-z.2)) < 26/10^8

theorem band_bounds {z : Point} (h : band z) :
    |z.1-1| ≤ R ∧ |2*z.1-z.2| ≤ 2*R := by
  apply coords R_pos.le
  have hr := Real.sq_sqrt (show 0 ≤ rSq (z.1-1) (2*z.1-z.2) by unfold rSq; positivity)
  have hu : Real.sqrt (rSq (z.1-1) (2*z.1-z.2)) < R :=
    h.2.trans (by norm_num [R])
  exact hr.symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu.le 2)

theorem bands (z : Point) (h : band z) :
    Positive z ∧ Positive (reflect z) ∧ ¬ band (reflect z) := by
  obtain ⟨hx,hy⟩ := band_bounds h
  rw [abs_le] at hx hy
  unfold R at hx hy
  refine ⟨⟨by linarith,by linarith⟩,⟨?_,?_⟩,?_⟩
  · simp only [reflect]; linarith
  · simp only [reflect]; linarith
  · intro h'
    have hb := (abs_le.mp (band_bounds h').1).2
    simp only [reflect,R] at hb
    linarith

theorem eleven_bands :
    ∃ S T : Orbit, PositiveCycle baseField S ∧ PositiveCycle baseField T ∧
      Repelling baseField S ∧ Attracting baseField T ∧ Surrounds baseField S p ∧
      Surrounds baseField T q ∧ (∀ z ∈ S, band z) ∧ (∀ z ∈ T, band (reflect z)) ∧
      Disjoint {u | Inside S u} {u | Inside T u} := by
  obtain ⟨S,T,_,hs,ht,hr,ha,hp,hq,hS,hT⟩ := eleven_pair
  refine ⟨S,T,hs,ht,hr,ha,hp,hq,fun z hz => radius_enclosure _ _ (hS z hz),
    fun z hz => radius_enclosure _ _ (hT z hz),?_⟩
  exact disjoint_left.mpr fun z hz hz' =>
    (inside_left (S := S) (fun w hw => hS w hw) hz).not_ge (inside_right hT hz').le

end ExampleLinks
end PositiveCycles
