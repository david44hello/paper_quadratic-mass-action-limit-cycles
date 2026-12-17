/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SectionCoordinate
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Return time and the section factor

Changing the hitting time adds a scalar multiple of the unperturbed
velocity to the fixed-time variation. The determinant with that
velocity therefore gives the same answer in both computations.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Transversal

open LocalFlow

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {v : Point}

def integral (f H : Field) (γ : ℝ → Point) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, Real.exp (∫ r in t..T, f.trace (γ r)) *
    cross (f.eval (γ t)) (H.eval (γ t))

def Response (f : Field) (γ : ℝ → Point) (T : ℝ) (v : Point) (D : Field → ℝ) : Prop :=
  D f = 0 ∧ (∃ R > (0:ℝ), ∀ᶠ g in 𝓝 f, FirstReturn g (γ 0) v R 0 (D g)) ∧
  ∀ (G : ℝ → Field) (H : Field), G 0 = f →
    HasDerivAt (fun s => (G s).coeffs) H.coeffs 0 →
    ∃ k, HasDerivAt (fun s => D (G s)) k 0 ∧
      k * cross (f.eval (γ 0)) v = integral f H γ T

open scoped ContDiff

variable {τ : Coords → ℝ}

theorem Hit.tangent (ht : Hit f γ T v τ) (h : PeriodicSolution f γ T)
    {G : ℝ → Field} {H : Field} (hg : G 0 = f)
    (hd : HasDerivAt (fun s => (G s).coeffs) H.coeffs 0) {w : Point}
    (hw : HasDerivAt (fun s => flow (G s) (γ 0) T) w 0) :
    ∃ b : ℝ, HasDerivAt (fun s => τ (G s).coeffs) b 0 ∧
      HasDerivAt (fun s => endpoint (γ 0) τ (G s).coeffs) (w + b • f.eval (γ 0)) 0 := by
  let L := fderiv ℝ (position (γ 0)) (f.coeffs,T)
  have hl : HasFDerivAt (position (γ 0)) L (f.coeffs,T) :=
    ((smooth_position h h.1.le).differentiableAt (by simp)).hasFDerivAt
  have h₁ : L (H.coeffs,0) = w := by
    have ha := hl.comp_hasDerivAt_of_eq (0:ℝ) (hd.prodMk (hasDerivAt_const 0 T)) (by simp [hg])
    exact ha.unique hw
  have h₂ : L (0,1) = f.eval (γ 0) := by
    have he : HasDerivAt (fun b => position (γ 0) (f.coeffs,b)) (f.eval (γ 0)) T := by
      have hh : γ T = γ 0 := by simpa using h.2.1 0
      simp only [reference_position h]
      simpa only [hh] using h.2.2.1 T
    exact (hl.comp_hasDerivAt_of_eq T ((hasDerivAt_const T f.coeffs).prodMk
      (hasDerivAt_id' T)) rfl).unique he
  have hτ : DifferentiableAt ℝ τ (G 0).coeffs := by
    rw [hg]
    exact ht.smooth.differentiableAt (by simp)
  let b := deriv (fun s => τ (G s).coeffs) 0
  have hb : HasDerivAt (fun s => τ (G s).coeffs) b 0 :=
    (hτ.comp 0 hd.differentiableAt).hasDerivAt
  refine ⟨b,hb,?_⟩
  have heq : L (H.coeffs,b) = w + b • f.eval (γ 0) := by
    rw [show (H.coeffs,b) = (H.coeffs,(0:ℝ)) + b • ((0:Coords),(1:ℝ)) by simp,
      map_add,map_smul,h₁,h₂]
  rw [← heq]
  exact hl.comp_hasDerivAt_of_eq 0 (hd.prodMk hb) (by simp [hg,ht.base])

theorem Hit.derivative (ht : Hit f γ T v τ) (h : PeriodicSolution f γ T)
    (hv : cross (f.eval (γ 0)) v ≠ 0) (G : ℝ → Field) (H : Field) (hg : G 0 = f)
    (hd : HasDerivAt (fun s => (G s).coeffs) H.coeffs 0) :
    ∃ k, HasDerivAt (fun s => displacement f (γ 0) v τ (G s)) k 0 ∧
      k * cross (f.eval (γ 0)) v = integral f H γ T := by
  obtain ⟨w,hw,hw'⟩ := terminal_family h (Section.Timing.canonical h) G H hg hd
  obtain ⟨b,_,hb⟩ := ht.tangent h hg hd hw'
  have ha := Examples.Flux.cross_deriv (hasDerivAt_const (0:ℝ) (f.eval (γ 0)))
    (hb.sub_const (γ 0))
  refine ⟨_,ha.div_const (cross (f.eval (γ 0)) v),?_⟩
  rw [div_mul_cancel₀ _ hv]
  refine Eq.trans ?_ (show cross (f.eval (γ 0)) w = integral f H γ T from hw)
  simp [cross]
  ring

theorem response (h : PeriodicSolution f γ T)
    (hs : ∀ t ∈ Ioo 0 T, γ t ≠ γ 0) (hv : cross (f.eval (γ 0)) v ≠ 0) :
    ∃ D, Response f γ T v D := by
  obtain ⟨τ,ht⟩ := hit_time h hv
  exact ⟨_,ht.fixed h,ht.first h hs hv,ht.derivative h hv⟩

end Transversal

end Coverage
end PositiveCycles
