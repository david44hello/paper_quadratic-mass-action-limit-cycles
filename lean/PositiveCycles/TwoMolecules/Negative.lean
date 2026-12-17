/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TwoMolecules.Variation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Strict negative divergence on the radial segments excludes an orbit -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace TwoMolecules

open Examples
open Examples.Flux (mix diff)

variable {C : Orbit} {f : Field} {p z : Point}

theorem mix_pos (hp : Positive p) (hz : Positive z) {s : ℝ} (hs : s ∈ Icc 0 1) :
    Positive (mix (p,z) s) := by
  have hh (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a + s*(b-a) := by
    rcases le_total a b with h|h
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hs.1 (sub_nonneg.mpr h))
    exact lt_of_lt_of_le hb (by linarith [mul_le_mul_of_nonpos_right hs.2 (sub_nonpos.mpr h)])
  simp only [mix,diff,Positive,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  exact ⟨hh _ _ hp.1 hz.1,hh _ _ hp.2 hz.2⟩

theorem regularize (hc : PeriodicOrbit f C) (hp : Positive p)
    (hz : ∀ z ∈ C, Positive z)
    (hn : ∀ x, Positive x → u x * f.trace x - du x (f.eval x) < 0) :
    ∃ e > (0:ℝ), ∀ z ∈ C, ∀ s ∈ Icc 0 1, divergence f e (mix (p,z) s) < 0 := by
  let P := fun (e : ℝ) (w : Point × ℝ) => numerator f e (mix (p,w.1) w.2) < 0
  have hk := hc.compact.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have hh : ∀ᶠ e in 𝓝 (0:ℝ), ∀ w ∈ C ×ˢ Icc (0:ℝ) 1, P e w := by
    apply hk.eventually_forall_of_forall_eventually
    rintro ⟨z,s⟩ ⟨ha,hb⟩
    have h := mix_pos hp (hz _ ha) hb
    have hu : 0 < u (mix (p,z) s) := mul_pos h.1 h.2
    have he : numerator f 0 (mix (p,z) s) < 0 := by
      rw [numerator,zero_mul,add_zero]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hu) (hn _ h)
    have ht : Continuous (fun q : ℝ × Point × ℝ => numerator f q.1 (mix (p,q.2.1) q.2.2)) := by
      unfold numerator u du Field.trace Quad.dx Quad.dy Field.eval Quad.eval mix diff
      fun_prop
    exact (ht.tendsto (0,z,s)).eventually (gt_mem_nhds he)
  obtain ⟨e,he,hh'⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨e,he,fun z ha s hb => ?_⟩
  rw [divergence_eq f he]
  exact div_neg_of_neg_of_pos (hh' (z,s) ⟨ha,hb⟩) (sq_pos_of_ne_zero (denom he _))

theorem strict_case (hc : PeriodicOrbit f C) (hz : ∀ z ∈ C, Positive z)
    (hn : ∀ x, Positive x → u x * f.trace x - du x (f.eval x) < 0) : False := by
  obtain ⟨p,hp⟩ := enclosed hc
  obtain ⟨e,he,hh⟩ := regularize hc (hp.2.positive hz) hz hn
  have hf : Continuous (fun z => flux f e (p,z)) :=
    (flux_cont f he).comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,hz',hm⟩ := hc.compact.exists_isMaxOn hc.nonempty hf.continuousOn
  obtain ⟨γ,hγ,hr,hd⟩ := hc.rebase hz'
  let path := fun t => (p,γ t)
  have hd₀ : HasDerivAt path (0,f.eval z) 0 :=
    (hasDerivAt_const 0 p).prodMk (by rw [← hγ]; exact hd 0)
  have hl : IsLocalMax (flux f e ∘ path) 0 := Eventually.of_forall fun s => by
    simp only [Function.comp_apply,path,hγ]
    exact hm (show γ s ∈ C by rw [← hr]; exact mem_range_self _)
  have ha : form f e (path 0).1 0 = 0 := by simp [form,cross]
  have hb : form f e (path 0).2 (f.eval z) = 0 := by simp [path,hγ,form,cross,mul_comm]
  have hzero := hl.hasDerivAt_eq_zero (variation f he hd₀ ha hb)
  rw [show path 0 = (p,z) by simp [path,hγ]] at hzero
  have hpos (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      0 < f.Q.dx p * density f e (p,z) (0,f.eval z) s := by
    have h := hh z hz' s (Ioc_subset_Icc_self hs)
    have ha' := orbit_rotation hc hp hz'
    convert mul_pos (mul_pos (neg_pos.mpr h) hs.1) ha' using 1
    simp only [density,mix,diff,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,smul_eq_mul]
    ring
  have hd' := density_continuous f he (p,z) (0,f.eval z)
  have hi := intervalIntegral.integral_pos zero_lt_one
    (continuous_const.mul hd' : Continuous (fun s => f.Q.dx p*density f e (p,z) (0,f.eval z) s)).continuousOn
    (fun s hs => (hpos s hs).le) ⟨1,right_mem_Icc.mpr zero_le_one,hpos 1 (right_mem_Ioc.mpr zero_lt_one)⟩
  simp only [Pi.mul_apply] at hi
  rw [intervalIntegral.integral_const_mul,hzero,mul_zero] at hi
  exact lt_irrefl _ hi

end TwoMolecules
end PositiveCycles
