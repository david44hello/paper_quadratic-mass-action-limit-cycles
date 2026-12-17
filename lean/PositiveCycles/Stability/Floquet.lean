/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Stability.Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Tangent and transverse eigenvectors of the time-period derivative -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Stability

open Section LocalFlow Examples
open scoped ContDiff

/-- If the transverse coordinate scales by d, subtracting the initial vector
from its image produces an eigenvector for d. -/
theorem transverse {A : Point →L[ℝ] Point} {w e : Point} {d : ℝ}
    (hw : w.2 ≠ 0) (ha : A w = w) (he : cross w e ≠ 0)
    (hc : cross w (A e) = d * cross w e) (hd : d-1 ≠ 0) :
    ∃ v : Point, cross w v ≠ 0 ∧ A v = d • v := by
  let p := A e - d • e
  have hp : w.2 • p = p.2 • w := by
    apply Prod.ext
    · simp only [p,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
      unfold cross at hc
      linarith
    · exact mul_comm _ _
  have hfix : A p = p := by
    apply smul_right_injective Point hw
    change w.2 • A p = w.2 • p
    rw [← map_smul,hp,map_smul,ha]
  refine ⟨A e - e,?_,?_⟩
  · have hm : cross w (A e - e) = (d-1) * cross w e := by
      simp only [cross,Prod.fst_sub,Prod.snd_sub] at hc ⊢
      linarith
    rw [hm]
    exact mul_ne_zero hd he
  · unfold p at hfix
    rw [map_sub,map_smul,sub_eq_iff_eq_add] at hfix
    rw [map_sub,hfix,smul_sub]
    abel

theorem phase_fixed {f : Field} {γ : ℝ → Point} {T : ℝ}
    (h : PeriodicSolution f γ T) (s : ℝ) : flow f (γ s) T = γ s := by
  have he := reference (shifted h s).1 T
  rw [zero_add,add_comm T s,h.2.1 s] at he
  exact he

theorem FirstReturn.floquet {f : Field} {C : Orbit} {P : ℝ → ℝ} {d : ℝ}
    (h : FirstReturn f C P d) :
    ∃ γ T, PeriodicSolution f γ T ∧ range γ = C ∧
      (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧ (f.eval (γ 0)).2 < 0 ∧
      d = Real.exp (logMultiplier f γ T) ∧
      (∀ᶠ y in 𝓝 (γ 0), ExistsAt f y T) ∧
      ∃ A : Point →L[ℝ] Point, HasFDerivAt (fun y => flow f y T) A (γ 0) ∧
        A (f.eval (γ 0)) = f.eval (γ 0) ∧
        ∃ v : Point, cross (f.eval (γ 0)) v ≠ 0 ∧ A v = d • v := by
  obtain ⟨γ,T,hγ,rfl,hmin,hn,rfl,_,_,_,hd,_⟩ := h
  have hr := propagated hγ T hγ.1.le
  let ι := fun y : Point => (f.coeffs,y,T)
  have hi : ContDiff ℝ ω ι := by unfold ι; fun_prop
  have hf : ContDiffAt ℝ ω (fun y => flow f y T) (γ 0) :=
    hr.1.comp (γ 0) (f := ι) hi.contDiffAt
  let A := fderiv ℝ (fun y => flow f y T) (γ 0)
  have ha : HasFDerivAt (fun y => flow f y T) A (γ 0) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have htan : A (f.eval (γ 0)) = f.eval (γ 0) := by
    have he := ha.comp_hasDerivAt (0:ℝ) (hγ.2.2.1 0)
    simp only [Function.comp_def,phase_fixed hγ] at he
    exact he.unique (hγ.2.2.1 0)
  refine ⟨γ,T,hγ,rfl,hmin,hn,rfl,(hi.continuous.tendsto _).eventually hr.2,A,ha,htan,?_⟩
  let e : Point := (1,0)
  obtain ⟨u,hu,hder⟩ := terminal_section hγ (Timing.canonical hγ) e
  have he : HasDerivAt (SectionPoint (γ 0) e) e 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add (γ 0)
  have hv : A e = u :=
    (ha.comp_hasDerivAt_of_eq (0:ℝ) he (by simp [SectionPoint])).unique hder
  exact transverse (e := e) hn.ne htan (by simp [cross,e,hn.ne]) (by rwa [hv]) hd

end Stability
end PositiveCycles
