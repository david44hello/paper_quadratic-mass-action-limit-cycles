/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Targets
public import PositiveCycles.Algebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Coefficient topology and affine pencils -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

@[simp] theorem Quad.eval_pencil (p q : Quad) (t : ℝ) (z : Point) :
    (p.pencil q t).eval z = p.eval z + t * q.eval z := by
  unfold Quad.eval Quad.pencil
  simp only
  ring

@[simp] theorem Quad.top_pencil (p q : Quad) (t : ℝ) (z : Point) :
    (p.pencil q t).top z = p.top z + t * q.top z := by
  simp only [Quad.top, Quad.pencil]
  ring

@[simp] theorem pencil_zero (f g : Field) : pencil f g 0 = f := by
  simp [pencil, Quad.pencil]

theorem eval_pencil (f g : Field) (t : ℝ) (z : Point) :
    (pencil f g t).eval z = f.eval z + t • g.eval z := by
  ext <;> simp [Field.eval, pencil]

theorem continuous_pencil (f g : Field) : Continuous (pencil f g) := by
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [Quad.coeffs, pencil, Quad.pencil] <;>
      fun_prop
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [Quad.coeffs, pencil, Quad.pencil] <;>
      fun_prop

theorem pencil_tendsto (f g : Field) : Tendsto (pencil f g) (𝓝[>] 0) (𝓝 f) := by
  simpa only [pencil_zero] using ((continuous_pencil f g).tendsto 0).mono_left nhdsWithin_le_nhds

theorem pencil_det_pos {f : Field} {z : Point} (hz : 0 < f.det z) (g : Field) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (pencil f g t).det z := by
  have hc : Continuous (fun t => (pencil f g t).det z) := by
    simp only [pencil, Field.det, Quad.pencil, Quad.dx, Quad.dy]
    fun_prop
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (by simpa only [pencil_zero] using hz))

theorem coeffs_continuous : Continuous Field.coeffs := continuous_induced_dom

theorem continuous_exchange : Continuous Field.exchange := by
  have h (i : Fin 6) : Continuous (fun f : Field => f.P.coeffs i) :=
    (continuous_apply i).comp coeffs_continuous.fst
  have g (i : Fin 6) : Continuous (fun f : Field => f.Q.coeffs i) :=
    (continuous_apply i).comp coeffs_continuous.snd
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i
    · exact g 0
    · exact g 2
    · exact g 1
    · exact g 5
    · exact g 4
    · exact g 3
  · apply continuous_pi
    intro i
    fin_cases i
    · exact h 0
    · exact h 2
    · exact h 1
    · exact h 5
    · exact h 4
    · exact h 3

end PositiveCycles
