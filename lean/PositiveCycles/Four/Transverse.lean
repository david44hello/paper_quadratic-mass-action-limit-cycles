/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.NearbyReturn
public import PositiveCycles.Examples.Rotation
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # A regular first integral separates points on a local horizontal section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Section Examples

/-- Along every curve the derivative of E is a nonzero multiple of
the area pairing of the vector field and the velocity. -/
def Transverse (f : Field) (V : Set Point) (E : Point → ℝ) :=
  ∀ (γ : ℝ → Point) (t : ℝ) (v : Point), γ t ∈ V → HasDerivAt γ v t →
    ∃ k : ℝ, k ≠ 0 ∧ HasDerivAt (E ∘ γ) (k * cross (f.eval (γ t)) v) t

namespace Transverse

variable {f : Field} {V : Set Point} {E : Point → ℝ} {x : Point} {s d R : ℝ}

theorem returns (h : Transverse f V E) (hr : ReturnsIn f x R s d V) :
    E (point x (s+d)) = E (point x s) := by
  obtain ⟨b,η,hb,hh,he,_,_,hV⟩ := hr
  have hd (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt (E ∘ η) 0 t := by
    obtain ⟨_,_,hk⟩ := h η t _ (hV ht) (hh.2 t ht)
    simpa [cross,mul_comm] using hk
  simpa only [Function.comp_apply,hh.1,he] using Turn.fixed_component hb.le hd

theorem horizontal (h : Transverse f V E) (hs : point x s ∈ V)
    (hn : (f.eval (point x s)).2 ≠ 0) : deriv (E ∘ point x) s ≠ 0 := by
  have hd : HasDerivAt (point x) ((1,0) : Point) s :=
    ((hasDerivAt_id' s).const_add x.1).prodMk (hasDerivAt_const s x.2)
  obtain ⟨k,hk,h₁⟩ := h _ _ _ hs hd
  rw [h₁.deriv]
  exact mul_ne_zero hk (by simpa [cross] using hn)

theorem injective_section (h : Transverse f V E) (ho : IsOpen V) (hx : x ∈ V)
    (hn : (f.eval x).2 ≠ 0) :
    ∃ I ∈ 𝓝 (0:ℝ), InjOn (E ∘ point x) I ∧ ∀ s ∈ I, (f.eval (point x s)).2 ≠ 0 := by
  have hh : Continuous (fun s => (f.eval (point x s)).2) :=
    (f.smooth.continuous.comp (continuous_point x)).snd
  have h₁ : ∀ᶠ s in 𝓝 (0:ℝ), point x s ∈ V :=
    (continuous_point x).continuousAt (ho.mem_nhds (by simpa using hx : point x 0 ∈ V))
  have h₂ : ∀ᶠ s in 𝓝 (0:ℝ), (f.eval (point x s)).2 ≠ 0 :=
    (hh.continuousAt (x := (0:ℝ))).eventually_ne (by simpa using hn)
  obtain ⟨a,b,h₀,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h₁.and h₂)
  have key (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hlt : s < t)
      (he : (E ∘ point x) s = (E ∘ point x) t) : False := by
    have hh' (u : ℝ) (hu : u ∈ Icc s t) : deriv (E ∘ point x) u ≠ 0 := by
      have hm := hi (isPreconnected_Ioo.Icc_subset hs ht hu)
      exact h.horizontal hm.1 hm.2
    obtain ⟨u,hu,hz⟩ := exists_deriv_eq_zero hlt
      (fun u hu => (differentiableAt_of_deriv_ne_zero (hh' u hu)).continuousAt.continuousWithinAt) he
    exact hh' u (Ioo_subset_Icc_self hu) hz
  refine ⟨Ioo a b,isOpen_Ioo.mem_nhds h₀,?_,fun _ hs => (hi hs).2⟩
  intro s hs t ht he
  exact le_antisymm (le_of_not_gt fun hlt => key t s ht hs hlt he.symm)
    (le_of_not_gt fun hlt => key s t hs ht hlt he)

end Transverse

end Four
end PositiveCycles
