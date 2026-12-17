/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow
public import PositiveCycles.Nests
public import PositiveCycles.Examples.PolarSmooth
public import PositiveCycles.Examples.Multiplier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! # A horizontal section with fixed orientation and the scalar implicit equation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

def point (x : Point) (s : ℝ) : Point := (x.1+s,x.2)

theorem point_eq (x : Point) (s : ℝ) : SectionPoint x (1,0) s = point x s := by
  ext <;> simp [point,SectionPoint]

@[simp] theorem point_zero (x : Point) : point x 0 = x := by simp [point]

theorem continuous_point (x : Point) : Continuous (point x) := by unfold point; fun_prop

theorem point_inj (x : Point) : Function.Injective (point x) :=
  fun _ _ he => add_left_cancel (congrArg Prod.fst he)

theorem shifted (h : PeriodicSolution f γ T) (u : ℝ) :
    PeriodicSolution f (fun t => γ (t+u)) T ∧ range (fun t => γ (t+u)) = range γ := by
  refine ⟨⟨h.1,h.2.1.add_const u,fun t => (h.2.2.1 (t+u)).comp_add_const t u,?_⟩,?_⟩
  · obtain ⟨a,b,hn⟩ := h.2.2.2
    exact ⟨a-u,b-u,by simpa using hn⟩
  · ext y
    exact ⟨fun ⟨t,ht⟩ => ⟨t+u,ht⟩, fun ⟨t,ht⟩ => ⟨t-u,by simpa using ht⟩⟩

theorem downward (h : PeriodicSolution f γ T) (hp : Inside (range γ) p) :
    ∃ t, (f.eval (γ t)).2 < 0 := by
  obtain ⟨u,hu,a,ha⟩ := hp.hit (0,1) (by simp)
  obtain ⟨v,hv,b,hb⟩ := hp.hit (0,-1) (by simp)
  have hu' : 0 < u := hu.lt_of_ne fun he => hp.1 ⟨a,by simpa [← he] using ha⟩
  by_contra! hn
  have hm : Monotone (fun t => (γ t).2) :=
    monotone_of_hasDerivAt_nonneg (fun t => vel_snd (h.2.2.1 t)) hn
  obtain ⟨n,hn'⟩ := exists_nat_gt ((a-b)/T)
  have hle : (γ a).2 ≤ (γ (b+n*T)).2 := hm (by linarith [(div_lt_iff₀ h.1).mp hn'])
  rw [h.2.1.nat_mul n b,ha,hb] at hle
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul] at hle
  linarith

theorem choose_origin (hc : PeriodicOrbit f C) (hp : Inside C p) :
    ∃ (γ : ℝ → Point) (T : ℝ), PeriodicSolution f γ T ∧ range γ = C ∧
      (f.eval (γ 0)).2 < 0 ∧ ∀ s ∈ Ioo 0 T, γ s ≠ γ 0 := by
  obtain ⟨γ,T,h,rfl⟩ := hc
  obtain ⟨u,hu⟩ := downward h hp
  obtain ⟨hs,hr⟩ := shifted h u
  obtain ⟨P,hp',hleast⟩ := ChordZero.least_period hs
  refine ⟨_,P,hp',hr,by simpa using hu,fun s h' => ?_⟩
  simpa using hleast s h' 0

theorem implicit_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : E} {F : E × ℝ → ℝ} {b : ℝ}
    (h : ContDiffAt ℝ ω F (a,t)) (hd : HasDerivAt (fun u => F (a,u)) b t) (hb : b ≠ 0) :
    ∃ τ : E → ℝ, τ a = t ∧ ContDiffAt ℝ ω τ a ∧
      (∀ᶠ y in 𝓝 a, F (y,τ y) = F (a,t)) ∧
      ∀ᶠ z in 𝓝 (a,t), F z = F (a,t) ↔ τ z.1 = z.2 := by
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ F (a,t) ∘L .inr ℝ E ℝ).IsInvertible := by
    apply Oval.invertible
    have he := (h.differentiableAt hn).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) a t)
    exact (he.hasDerivAt.unique hd).trans_ne hb
  exact ⟨h.implicitFunction hn hi,h.implicitFunction_apply_self hn hi,
    h.contDiffAt_implicitFunction hn hi,h.eventually_apply_implicitFunction hn hi,
    h.eventually_apply_eq_iff_implicitFunction hn hi⟩

end Section
end PositiveCycles
