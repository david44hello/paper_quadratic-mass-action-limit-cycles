/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coprime.Mean
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Nonisolation by dilation about the mean -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coprime

variable {f g : Field} {γ : ℝ → Point} {T : ℝ} {S : Orbit}

theorem dilate_eval {p : Point} (ha : Affine f) (hp : Equilibrium f p) (a : ℝ) (z : Point) :
    f.eval (dilate p a z) = a • f.eval z := by
  have hh (q : Quad) (hq : q.xx = 0 ∧ q.xy = 0 ∧ q.yy = 0) (he : q.eval p = 0) :
      q.eval (dilate p a z) = a * q.eval z := by
    simp only [Quad.eval,hq.1,hq.2.1,hq.2.2,dilate,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he ⊢
    linear_combination (1-a)*he
  exact Prod.ext (hh f.P ha.1 (congrArg Prod.fst hp)) (hh f.Q ha.2 (congrArg Prod.snd hp))

theorem dilated {p : Point} (ha : Affine f) (h : PeriodicSolution f γ T)
    (hp : Equilibrium f p) {a : ℝ} (hp' : 1 < a) :
    PeriodicSolution f (dilate p a ∘ γ) T ∧ range (dilate p a ∘ γ) ≠ range γ := by
  have hn : 0 < a := zero_lt_one.trans hp'
  refine ⟨⟨h.1,h.2.1.comp _,?_,?_⟩,?_⟩
  · intro t
    rw [Function.comp_apply,dilate_eval ha hp]
    exact (((h.2.2.1 t).sub_const p).const_smul a).const_add p
  · obtain ⟨s,t,hne⟩ := h.2.2.2
    refine ⟨s,t,fun he => hne ?_⟩
    exact sub_left_inj.mp (smul_right_injective Point hn.ne' (add_left_cancel he))
  · obtain ⟨x,hx,hmax⟩ := h.compact.exists_isMaxOn (range_nonempty _)
      (show Continuous (fun z => ‖z-p‖) from (continuous_id.sub continuous_const).norm).continuousOn
    have ho : PeriodicOrbit f (range γ) := ⟨γ,T,h,rfl⟩
    have hx' : x ≠ p := fun he => ho.regular (he ▸ hx) hp
    have hu : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx')
    intro he
    have hm : dilate p a x ∈ range γ := by
      rw [← he,range_comp]
      exact mem_image_of_mem _ hx
    have hh : ‖dilate p a x-p‖ ≤ ‖x-p‖ := hmax hm
    rw [dilate,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hn] at hh
    exact (lt_mul_of_one_lt_left hu hp').not_ge hh

theorem dilations (ha : Affine f) (h : PeriodicSolution f γ T) {V : Orbit}
    (ho : IsOpen V) (hv : range γ ⊆ V) :
    ∀ᶠ a in 𝓝[>] (1:ℝ), PeriodicSolution f (dilate (mean γ T) a ∘ γ) T ∧
      range (dilate (mean γ T) a ∘ γ) ⊆ V ∧
      range (dilate (mean γ T) a ∘ γ) ≠ range γ := by
  let p := mean γ T
  have hh : ∀ᶠ a in 𝓝 (1:ℝ), ∀ z ∈ range γ, dilate p a z ∈ V := by
    apply h.compact.eventually_forall_of_forall_eventually
    intro z hz
    have hc : Continuous (fun y : ℝ × Point => dilate p y.1 y.2) := by unfold dilate; fun_prop
    exact (hc.tendsto (1,z)).eventually (ho.mem_nhds (by simpa [dilate] using hv hz))
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a he ha'
  obtain ⟨hs,hn⟩ := dilated ha h (average ha h) (show 1 < a from ha')
  exact ⟨hs,range_subset_iff.mpr (fun t => he _ (mem_range_self t)),hn⟩

theorem no_affine (ha : Affine f) (S : Orbit) : ¬ LimitCycle f S := by
  rintro ⟨⟨γ,T,h,rfl⟩,V,ho,hv,hi⟩
  obtain ⟨a,ha',hv',hn⟩ := (dilations ha h ho hv).exists
  exact hn (hi _ ⟨_,_,ha',rfl⟩ hv')

end Coprime
end PositiveCycles
