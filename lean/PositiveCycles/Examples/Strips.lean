/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Interior
public import PositiveCycles.Nests
public import PositiveCycles.Slices
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two straight barriers for the nest at the first equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Strip

open Set

variable {S : Orbit} {z : Point}

def upper : Line := ⟨-2,1,1⟩
def right : Line := ⟨-1,0,1+offset⟩

theorem barrier (h : S ∈ Nest baseField p) {l : Line} (hl : l.proper) (hp : 0 < l.eval p)
    (he : ∀ z, z ∈ S ∨ Inside S z → l.eval z = 0 →
      l.linear (baseField.eval z) = 0 → Equilibrium baseField z) :
    ∀ z ∈ S, 0 < l.eval z := by
  by_contra! hn
  have ht : ∀ z ∈ S, l.eval z = 0 → l.linear (baseField.eval z) ≠ 0 :=
    fun z hz h₀ h₁ => h.1.1.regular hz (he z (.inl hz) h₀ h₁)
  obtain ⟨x,-,y,-,hx,hy,ha,hb,hc⟩ :=
    jordan_slices baseField S p l h.1 h.2.2 hl hp hn ht
  let w := fun t : ℝ => (1-t) • x + t • y
  let g := fun t => l.linear (baseField.eval (w t))
  have hg : Continuous g := by unfold g Line.linear Field.eval Quad.eval w; fun_prop
  obtain ⟨t,ht',hz⟩ := intermediate_value_Ioo zero_le_one hg.continuousOn
    (show (0:ℝ) ∈ Ioo (g 0) (g 1) by simpa [g,w] using And.intro ha hb)
  have hw : l.eval (w t) = 0 := by
    simp only [Line.eval,Line.linear,w,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    linear_combination (1-t)*hx + t*hy
  have hs : Surrounds baseField S (w t) := ⟨he _ (.inr (hc _ ht')) hw hz,hc _ ht'⟩
  exact hp.ne' (((unique_focus h.1.1).1.unique hs h.2) ▸ hw)

theorem below (h : S ∈ Nest baseField p) : ∀ z ∈ S, 0 < upper.eval z := by
  apply barrier h (by simp [upper,Line.proper]) (by norm_num [upper,Line.eval,Line.linear,p])
  intro z _ hz hn
  have hv : (toLocal z).2 = 1 := by
    simp only [upper,Line.eval,Line.linear,toLocal] at hz ⊢
    linarith
  have hx := (local_equations z).1
  rw [hv,du] at hx
  simp only [upper,Line.linear] at hn
  exact Prod.ext (by change (baseField.eval z).1 = 0; linarith)
    (by change (baseField.eval z).2 = 0; linarith)

theorem v_lt (h : S ∈ Nest baseField p) (hz : z ∈ S ∨ Inside S z) :
    (toLocal z).2 < 1 := by
  have hp : 0 < upper.eval z := hz.elim (below h z)
    (fun hi => hi.half_plane upper (by simp [upper,Line.proper]) (below h))
  simp only [upper,Line.eval,Line.linear,toLocal] at hp ⊢
  linarith

theorem u_lt (h : S ∈ Nest baseField p) (hz : z ∈ S) : (toLocal z).1 < offset := by
  have hp : ∀ w ∈ S, 0 < right.eval w := by
    apply barrier h (by simp [right,Line.proper]) (by norm_num [right,Line.eval,Line.linear,p,offset,μ])
    intro w hw h₀ hn
    have hu : (toLocal w).1 = offset := by
      simp only [right,Line.eval,Line.linear,toLocal] at h₀ ⊢
      linarith
    have hv : (toLocal w).2 = 0 := by
      have hh := (local_equations w).1
      rw [du] at hh
      simp only [right,Line.linear] at hn
      have hz' : (toLocal w).2*((toLocal w).2-1) = 0 := by linarith
      exact (mul_eq_zero.mp hz').resolve_right (sub_ne_zero.mpr (v_lt h hw).ne)
    have he : w = saddle := by
      rw [← local_left w,show toLocal w = (offset,0) from Prod.ext hu hv]
      simp [fromLocal,saddle]
    exact he.symm ▸ saddles.1
  have hh := hp z hz
  simp only [right,Line.eval,Line.linear,toLocal] at hh ⊢
  linarith

end Strip

end PositiveCycles.Examples
