/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ExampleLinks.Affine
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two positive equilibria require four distinct reactant complexes -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Examples

namespace Support

variable {N : Network} {z w : Point}

theorem nonempty (hd : (massAction N).det z ≠ 0) : (sources N).Nonempty := by
  cases N with
  | nil => simp [massAction,collect,coeff,Field.det,Quad.dx,Quad.dy] at hd
  | cons a L => exact ⟨(a.i,a.j),by simp [sources]⟩

theorem injective (hz : Positive z) (he : Equilibrium (massAction N) z)
    (hd : (massAction N).det z ≠ 0) : Function.Injective (evaluate N) := by
  have hzero (t) (ht : evaluate N t = 0) : t = 0 := by
    have hh (i j) (ha : (i,j) ∈ sources N) : form t i j = 0 := congrFun ht ⟨(i,j),ha⟩
    have hr : Relates N z z t 0 := by
      intro i j ha
      rw [hh i j ha,mul_zero,zero_mul]
    have hp := constant hz he he hd hr
    obtain ⟨⟨i,j⟩,ha⟩ := nonempty hd
    exact Prod.ext (by simpa [form,hp] using hh i j ha) hp
  intro a b hab
  exact sub_eq_zero.mp (hzero (a-b) (by rw [map_sub,hab,sub_self]))

theorem interpolate (hz : Positive z) (he : Equilibrium (massAction N) z)
    (hd : (massAction N).det z ≠ 0) (hl : (sources N).card ≤ 3) :
    ∃ t, Relates N z w t 1 := by
  have hi := injective hz he hd
  have hdim : Module.finrank ℝ (ℝ × Point) = Module.finrank ℝ (↥(sources N) → ℝ) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    simpa [Point,Module.finrank_prod,Module.finrank_pi] using hl
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  obtain ⟨t,ht⟩ := hs (fun e =>
    (w.1^e.val.1*w.2^e.val.2)/(z.1^e.val.1*z.2^e.val.2))
  refine ⟨t,?_⟩
  intro i j ha
  have ht' : form t i j = (w.1^i*w.2^j)/(z.1^i*z.2^j) := congrFun ht ⟨(i,j),ha⟩
  rw [ht',mul_div_cancel₀ _ (mul_pos (pow_pos hz.1 i) (pow_pos hz.2 j)).ne',one_mul]

theorem same_point (hz : Positive z) (hw : Positive w)
    (he : Equilibrium (massAction N) z) (hd : (massAction N).det z ≠ 0)
    {b : ℝ} (h : ∀ i j, (i,j) ∈ sources N → z.1^i*z.2^j * b = w.1^i*w.2^j) :
    z = w := by
  obtain ⟨⟨i,j⟩,ha⟩ := nonempty hd
  have hb : 0 < b := pos_of_mul_pos_right
    ((h i j ha).trans_gt (mul_pos (pow_pos hw.1 i) (pow_pos hw.2 j)))
    (mul_pos (pow_pos hz.1 i) (pow_pos hz.2 j)).le
  let t : ℝ × Point :=
    (Real.log b, Real.log z.1 - Real.log w.1, Real.log z.2 - Real.log w.2)
  have ht : evaluate N t = 0 := by
    funext e
    obtain ⟨⟨k,l⟩,he'⟩ := e
    change form t k l = 0
    have hm := congrArg Real.log (h k l he')
    rw [Real.log_mul (mul_pos (pow_pos hz.1 _) (pow_pos hz.2 _)).ne' hb.ne',
      Real.log_mul (pow_pos hz.1 _).ne' (pow_pos hz.2 _).ne',
      Real.log_mul (pow_pos hw.1 _).ne' (pow_pos hw.2 _).ne'] at hm
    simp only [Real.log_pow] at hm
    unfold form t
    linarith
  have heq := injective hz he hd (ht.trans (map_zero _).symm)
  have eq₁ : Real.log z.1 = Real.log w.1 := sub_eq_zero.mp (congrArg (fun x => x.2.1) heq)
  have eq₂ : Real.log z.2 = Real.log w.2 := sub_eq_zero.mp (congrArg (fun x => x.2.2) heq)
  exact Prod.ext (by rw [← Real.exp_log hz.1,← Real.exp_log hw.1,eq₁])
    (by rw [← Real.exp_log hz.2,← Real.exp_log hw.2,eq₂])

end Support

/-- With at most three distinct exponent pairs, every array of monomial ratios
interpolates by an affine form. Nonsingularity forces this form to be constant.
Taking logarithms forces equality of both coordinates. -/
theorem four_sources {N : Network} (_ha : Admissible N) {z w : Point} (hz : Positive z)
    (hw : Positive w) (hne : z ≠ w) (he : Equilibrium (massAction N) z)
    (he' : Equilibrium (massAction N) w) (hd : (massAction N).det z ≠ 0) :
    4 ≤ (sources N).card := by
  by_contra! hl
  obtain ⟨t,ht⟩ := Support.interpolate (w := w) hz he hd (by omega)
  have hc := Support.constant hz he he' hd ht
  apply hne
  apply Support.same_point hz hw he hd (b := t.1)
  intro i j ha'
  have hm := ht i j ha'
  simpa only [Support.form,hc,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,one_mul] using hm

end ExampleLinks
end PositiveCycles
