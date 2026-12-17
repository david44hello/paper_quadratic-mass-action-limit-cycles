/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SharedPencils
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! # Isolated determinant zeros on the periodic trajectory

It is the second coordinate that has a simple zero. The determinant
itself includes its square and need not change sign there.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Shared

variable {m : Shared} {H : Field}

private theorem zero_iff (hh : Allowed H) {z : Point} (hu : z.1 ≠ 0) :
    cross (m.field.eval z) (H.eval z) = 0 ↔ z.2 = 0 := by
  have ha := (sub_pos.mpr m.greater).ne'
  have hn (w y : Point) : cross w (-y) = -cross w y := by
    simp [cross]
    ring
  obtain ⟨u,v⟩ := z
  change u ≠ 0 at hu
  obtain ⟨hm,hv⟩ := m.determinants u v
  rcases hh with rfl | rfl | rfl | rfl <;> simp [opposite_eval, hn, hm, hv, ha, hu]

private theorem transverse {z : Point} (hz : m.field.eval z ≠ 0) (hv : z.2 = 0) :
    (m.field.eval z).2 ≠ 0 := by
  obtain ⟨u,v⟩ := z
  change v = 0 at hv
  rw [equations, hv] at hz ⊢
  simp only [mul_zero, zero_add] at hz ⊢
  exact fun h => hz (Prod.ext h h)

theorem isolated {γ : ℝ → Point} {T : ℝ} (hγ : PeriodicSolution m.field γ T)
    (h : ∀ t, (γ t).1 ≠ 0) {H : Field} (hh : Allowed H) {t : ℝ}
    (ht : cross (m.field.eval (γ t)) (H.eval (γ t)) = 0) :
    IsolatedZero (fun s => cross (m.field.eval (γ s)) (H.eval (γ s))) t := by
  have ho : PeriodicOrbit m.field (range γ) := ⟨γ,T,hγ,rfl⟩
  have hv := (zero_iff hh (h t)).mp ht
  have hn := transverse (ho.regular (mem_range_self t)) hv
  have hd : HasDerivAt (fun s => (γ s).2) (m.field.eval (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ.2.2.1 t)
  refine ⟨ht, ?_⟩
  filter_upwards [hd.tendsto_slope.eventually (eventually_ne_nhds hn)] with s hs
  intro he
  have hz := (zero_iff hh (h s)).mp he
  exact hs (by simp [slope_def_field, hv, hz])

end Shared

end Coverage
end PositiveCycles
