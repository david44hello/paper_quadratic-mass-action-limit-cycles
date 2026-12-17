/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.TriangleSum
import Mathlib.Tactic.Linarith

/-! # Large triangles contain the selected contours and enclosed regions -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Triangle
open scoped unitInterval

variable {C : Orbit} {f : Field} {R : ℝ}

/-- The three strict linear inequalities extend to every bounded
component of the complement. -/
theorem inside_triangle {p : Point} (hp : Inside C p)
    (hc : ∀ z ∈ C, triangleInterior R z) : triangleInterior R p := by
  refine ⟨hp.positive (fun z hz => (hc z hz).1), ?_⟩
  obtain ⟨t, ht, hz⟩ := hp.hit ((1,0):Point) (by simp)
  have he := (hc _ hz).2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_one, mul_zero, add_zero] at he
  linarith

theorem contour_bounded (hc : PositiveCycle f C) :
    ∀ᶠ R in atTop, ∀ z ∈ C, triangleInterior R z := by
  obtain ⟨B,hB⟩ := hc.1.1.compact.bddAbove_image
    (f := fun z : Point => z.1 + z.2) (continuous_fst.add continuous_snd).continuousOn
  filter_upwards [eventually_gt_atTop B] with R hr
  exact fun z hz => ⟨hc.2 z hz, (hB (mem_image_of_mem _ hz)).trans_lt hr⟩

theorem bounded_zeros (hs : {p | Equilibrium f p}.Finite) :
    ∀ᶠ R in atTop, ∀ p, Equilibrium f p → p.1 + p.2 < R :=
  hs.eventually_all.mpr (fun p _ => eventually_gt_atTop (p.1+p.2))

theorem edge_regular (hr : 0 < R)
    (h : ∀ p, Equilibrium f p → 0 ≤ p.1 → 0 ≤ p.2 → triangleInterior R p) :
    Regular f R := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (lt_irrefl (0:ℝ)) (h _ ht (mul_nonneg hr.le t.2.1) le_rfl).1.2
  · intro t ht
    have hx : (Triangle.diagonal R t).1 = R-(t:ℝ)*R := by
      simp [Triangle.diagonal, sub_eq_add_neg]
    have hy : (Triangle.diagonal R t).2 = (t:ℝ)*R := by simp [Triangle.diagonal]
    have he := (h _ ht (by rw [hx]; exact sub_nonneg.mpr (mul_le_of_le_one_left hr.le t.2.2))
      (by rw [hy]; exact mul_nonneg t.2.1 hr.le)).2
    rw [hx,hy,sub_add_cancel] at he
    exact (lt_irrefl R) he
  · intro t ht
    exact (lt_irrefl (0:ℝ)) (h _ ht le_rfl (mul_nonneg hr.le t.2.1)).1.1

end Coverage
end PositiveCycles
