/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Motion
public import PositiveCycles.Four.Strip
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Lifting periodic images with an everywhere positive clock -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

variable {S T : Orbit} {P : ℝ} {γ : ℝ → Point}

/-- Retain a point of the original image at every transformed parameter value. -/
def Represents (m : Form) (p : Point) (l r : ℝ) (S : Orbit) :=
  ∃ U Z R : ℝ → ℝ, ∃ P : ℝ, Lienard.Curve l (slope p) r (m.F p) (m.g p) U Z R P ∧
    ∀ t, m.back p (U t) (Z t) ∈ S

theorem represents (h : Band m p l r) (hs : S ∈ Nest m.field p) (hi : proj S ⊆ Ioo l r) :
    Represents m p l r S := by
  obtain ⟨γ,P,hγ,rfl⟩ := hs.1.1
  let U := slope ∘ γ
  let Z := m.height p ∘ γ
  let R := m.rate p ∘ U
  have hx (t : ℝ) := Form.half_plane hs h.off _ (mem_range_self t)
  have hu (t : ℝ) : U t ∈ Ioo l r := hi ⟨_,mem_range_self t,rfl⟩
  have hd (t : ℝ) : HasDerivAt U (R t * (m.F p (U t) - exp (Z t))) t :=
    h.moving_u (hγ.2.2.1 t) (hx t) (hu t)
  have he (t : ℝ) : HasDerivAt Z (R t * m.g p (U t)) t :=
    h.moving_z (hγ.2.2.1 t) (mul_ne_zero_iff.mp (hx t).ne').2 (hu t)
  have hc : Continuous R := continuous_iff_continuousAt.mpr fun t =>
    (h.smooth_rate.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hu t))).comp
      (hd t).continuousAt
  have hmem (t : ℝ) : m.back p (U t) (Z t) ∈ range γ :=
    ⟨t,(m.back_eq p (hx t)).symm⟩
  have hreg (t : ℝ) : (U t,Z t) ≠ (slope p,0) := by
    intro eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    have hh := hmem t
    rw [h₁,h₂,m.base p h.off] at hh
    exact hs.2.2.1 hh
  have perU : Function.Periodic U P := hγ.2.1.comp slope
  have perZ : Function.Periodic Z P := hγ.2.1.comp (m.height p)
  rcases Form.fixed_sign hc (fun t => h.rate_ne (hu t)) with hpos|hneg
  · exact ⟨U,Z,R,P,⟨hγ.1,perU,perZ,hc,hpos,hu,hreg,hd,he⟩,hmem⟩
  refine ⟨fun t => U (P-t),fun t => Z (P-t),fun t => -R (P-t),P,
    ⟨hγ.1,perU.const_sub P,perZ.const_sub P,(hc.comp (continuous_const.sub continuous_id)).neg,
      fun t => neg_pos.mpr (hneg _),fun _ => hu _,fun _ => hreg _,?_,?_⟩,fun _ => hmem _⟩
  · intro t
    simpa only [Function.comp_def,mul_neg_one,neg_mul] using!
      (hd (P-t)).comp t ((hasDerivAt_id' t).const_sub P)
  · intro t
    simpa only [Function.comp_def,mul_neg_one,neg_mul] using!
      (he (P-t)).comp t ((hasDerivAt_id' t).const_sub P)

theorem unique (h : Band m p l r) (hc : Lienard.Comparison) {I K : Set ℝ}
    (hsigns : m.TwoIntervals I K)
    (hs : S ∈ Nest m.field p) (ht : T ∈ Nest m.field p)
    (hi : proj S ⊆ Ioo l r) (hj : proj T ⊆ Ioo l r) : S = T := by
  obtain ⟨U,Z,R,P,hγ,h₁⟩ := h.represents hs hi
  obtain ⟨V,W,Q,B,hη,h₂⟩ := h.represents ht hj
  obtain ⟨t,s,hu,hz⟩ := hc (h.strip hsigns) hγ hη
  have hh := h₁ t
  rw [hu,hz] at hh
  by_contra hne
  exact disjoint_left.mp (hs.1.1.disjoint ht.1.1 hne) hh (h₂ s)

end Band

end Four
end PositiveCycles
