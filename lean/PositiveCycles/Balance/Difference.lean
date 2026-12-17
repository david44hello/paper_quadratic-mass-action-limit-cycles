/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Balance.Peak
public import PositiveCycles.Cherkas.Graphs
public import PositiveCycles.Cherkas.Restoring
public import PositiveCycles.Cherkas.Energy
public import PositiveCycles.Crossings
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Potential differences between points at equal Liénard height -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Balance

open Cherkas

variable {f : Field} {p q : Point} {a l h k : ℝ} {x z : ℝ → ℝ}

def difference (f : Field) (a k : ℝ) (x z : ℝ → ℝ) (y : ℝ) :=
  k*(potential f a (z y) - potential f a (x y))

def rate (f : Field) (k : ℝ) (x z : ℝ → ℝ) (y : ℝ) :=
  k*(primitive f (z y) - primitive f (x y))

theorem continuous_potential (b : Graph f a l h x) :
    ContinuousOn (fun y => potential f a (x y)) (Icc l h) := by
  intro y hy
  exact (potential_deriv f (b.side _ hy)).continuousAt.comp_continuousWithinAt (b.cont _ hy)

theorem ds (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (b : Graph f a l h x) {y : ℝ} (hy : y ∈ Ioo l h) (hne : x y ≠ a) :
    HasDerivAt (fun v => potential f a (x v)) (primitive f (x y)-y) y := by
  have hs := b.side _ (Ioo_subset_Icc_self hy)
  have hg := right_ne_zero_of_mul ((restoring hf.1 ha).2 _ hs hne).ne'
  simpa only [mul_div_cancel₀ _ hg] using! (potential_deriv f hs).comp y (b.slope _ hy)

theorem derivative (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (o : Oval f a l h x z) (k : ℝ) (y : ℝ) (hy : y ∈ Ioo l h) :
    HasDerivAt (difference f a k x z) (rate f k x z y) y := by
  have hz := ds hf ha o.right hy (o.gt _ hy).ne'
  have hx := ds hf ha o.left hy (o.lt _ hy).ne
  simpa only [difference,rate,sub_sub_sub_cancel_right] using! (hz.sub hx).const_mul k

theorem end_sign (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (o : Oval f a l h x z) {t : ℝ} (ht : t ∈ Icc l h) (hx : x t = a) (hz : z t = a)
    {b : Filter ℝ} (hb : b ≤ 𝓝 t) (hi : ∀ᶠ y in b, y ∈ Ioo l h)
    (hk : 0 < k*damp f a) : ∀ᶠ y in b, 0 < rate f k x z y := by
  have hie : b ≤ 𝓝[Icc l h] t :=
    le_inf hb (le_principal_iff.mpr (hi.mono fun _ hy => Ioo_subset_Icc_self hy))
  have hl : Tendsto x b (𝓝[<] a) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hx ▸ (o.left.cont _ ht).tendsto.mono_left hie,hi.mono o.lt⟩
  have hr : Tendsto z b (𝓝[>] a) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hz ▸ (o.right.cont _ ht).tendsto.mono_left hie,hi.mono o.gt⟩
  have he := ((primitive_deriv hf.1 (focus_ne hf.1 ha)).sub_const
    (primitive f a)).const_mul k
  have hs := Slices.up_of_pos he (by simp) hk
  filter_upwards [hl.eventually hs.1,hr.eventually hs.2] with y h₁ h₂
  unfold rate
  linarith only [h₁,h₂]

end Balance
end PositiveCycles
