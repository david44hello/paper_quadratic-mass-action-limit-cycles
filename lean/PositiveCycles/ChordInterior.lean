/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Nests
import Mathlib.Tactic.Ring

/-! # Equilibria on chords and stability of their location -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples Examples.ChordZero Metric

variable {f : Field} {C : Orbit} {x y p : Point} {t : ℝ}

/-- For a quadratic field, an equilibrium on a chord is surrounded by
the periodic orbit. The restriction normal to the chord has at most one
further zero, so at least one of its rays has a consistent crossing sign. -/
theorem chord_interior (hc : PeriodicOrbit f C) (hx : x ∈ C) (hy : y ∈ C)
    (ht : t ∈ Icc (0:ℝ) 1) (he : Equilibrium f (x+t • (y-x))) :
    Inside C (x+t • (y-x)) := by
  have h₀ : 0 < t := ht.1.lt_of_ne fun e =>
    hc.regular hx (by simpa [Equilibrium, ← e] using he)
  have h₁ : t < 1 := ht.2.lt_of_ne fun e =>
    hc.regular hy (by simpa [Equilibrium, e] using he)
  have hv : y-x ≠ 0 := fun e => hc.regular hx (by simpa [Equilibrium, e] using he)
  let z := x+t • (y-x)
  rcases le_total 0 (lin f z (y-x) * quad f (y-x)) with h | h
  · refine inside_ray hc he hv h ⟨1-t, sub_pos.mpr h₁, ?_⟩
    rw [add_assoc, ← add_smul, show t+(1-t) = 1 by ring, one_smul, add_sub_cancel]
    exact hy
  · have hh : 0 ≤ lin f z (-(y-x)) * quad f (-(y-x)) := by
      rw [lin_neg, quad_neg, mul_neg]
      exact neg_nonneg.mpr h
    exact inside_ray hc he (neg_ne_zero.mpr hv) hh ⟨t,h₀,by rwa [smul_neg, add_neg_cancel_right]⟩

theorem joint_field : Continuous (fun a : Field × Point => a.1.eval a.2) := by
  have h (c : Field → Fin 6 → ℝ) (hc : Continuous c) :
      Continuous (fun a : Field × Point => c a.1 0 + c a.1 1*a.2.1 + c a.1 2*a.2.2 +
        c a.1 3*a.2.1^2 + c a.1 4*a.2.1*a.2.2 + c a.1 5*a.2.2^2) := by fun_prop
  exact (h _ coeffs_continuous.fst).prodMk (h _ coeffs_continuous.snd)

theorem chords_near (hc : PeriodicOrbit f C) (hp : Surrounds f C p) {W : Set Point}
    (ho : IsOpen W) (hw : p ∈ W) :
    ∃ U : Set Point, IsOpen U ∧ C ⊆ U ∧ ∀ᶠ g in 𝓝 f, ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Icc (0:ℝ) 1,
      Equilibrium g (x+t • (y-x)) → x+t • (y-x) ∈ W := by
  let loc (a : Field × (Point × Point) × ℝ) := a.2.1.1 + a.2.2 • (a.2.1.2 - a.2.1.1)
  have hl : Continuous loc := by unfold loc; fun_prop
  let O := {a : Field × (Point × Point) × ℝ | a.1.eval (loc a) ≠ 0 ∨ loc a ∈ W}
  have hO : IsOpen O :=
    (isOpen_ne_fun (joint_field.comp (continuous_fst.prodMk hl)) continuous_const).union
      (ho.preimage hl)
  have hsub : ({f} : Set Field) ×ˢ ((C ×ˢ C) ×ˢ Icc (0:ℝ) 1) ⊆ O := by
    rintro ⟨g,⟨x,y⟩,t⟩ ⟨hg,⟨hx,hy⟩,ht⟩
    obtain rfl : g = f := hg
    refine or_iff_not_imp_left.mpr fun he => ?_
    have hz : Equilibrium g (x+t • (y-x)) := not_ne_iff.mp he
    have heq := (unique_focus hc).1.unique (show Surrounds g C (x+t • (y-x))
      from ⟨hz,chord_interior hc hx hy ht hz⟩) hp
    change x+t • (y-x) ∈ W
    rwa [heq]
  have hpair := hc.compact.prod hc.compact
  obtain ⟨V,B,hV,hB,hf,hP,h₁⟩ := generalized_tube_lemma isCompact_singleton
    (hpair.prod isCompact_Icc) hO hsub
  obtain ⟨D,I,hD,_,hd,hi,h₂⟩ := generalized_tube_lemma hpair isCompact_Icc hB hP
  obtain ⟨X,Y,hX,hY,hx,hy,h₃⟩ := generalized_tube_lemma hc.compact hc.compact hD hd
  refine ⟨X ∩ Y,hX.inter hY,subset_inter hx hy,?_⟩
  filter_upwards [hV.mem_nhds (hf (mem_singleton _))] with g hg
  intro x hx' y hy' t ht he
  have hh : (g,(x,y),t) ∈ O := h₁ ⟨hg,h₂ ⟨h₃ ⟨hx'.1,hy'.2⟩,hi ht⟩⟩
  exact hh.resolve_left (fun hn => hn he)

end PositiveCycles
