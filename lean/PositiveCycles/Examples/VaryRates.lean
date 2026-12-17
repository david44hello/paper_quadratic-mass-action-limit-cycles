/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Perturbation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # The full space of eight rate vectors -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Filter Topology Set

def varying (r : Rates) : Field :=
  ⟨⟨0,-r 1,r 2,r 4,-r 3,r 6⟩,⟨r 0,0,-r 2,r 5,-r 3,r 7⟩⟩

theorem varying_field (r : Rates) : massAction (networkAt r) = varying r := by
  norm_num [massAction,collect,coeff,networkAt,Reaction.dx,Reaction.dy,varying]

theorem exact_network (k : ℝ) : networkAt (ratesAt k) = eight k := rfl

theorem varying_exact (k : ℝ) : varying (ratesAt k) = eightField k := by
  simp [varying,ratesAt,eightField]

theorem fixed_steps (r : Rates) :
    DistinctSteps (networkAt r) ∧ SmallProducts (networkAt r) := by
  norm_num [DistinctSteps,SmallProducts,networkAt]

theorem allowed_iff (r : Rates) : Admissible (networkAt r) ↔ ∀ i, 0 < r i := by
  norm_num [Admissible,networkAt,Fin.forall_fin_succ]

theorem nearby_allowed {k : ℝ} (hk : ExactEight k) :
    ∀ᶠ r in 𝓝 (ratesAt k), Admissible (networkAt r) := by
  have hpos := (allowed_iff (ratesAt k)).mp hk.admissible
  simp only [allowed_iff,eventually_all]
  exact fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hpos i))

theorem varying_eval : Continuous (fun x : Rates × Point => (varying x.1).eval x.2) := by
  unfold varying Field.eval Quad.eval
  fun_prop

theorem varying_trace : Continuous (fun x : Rates × Point => (varying x.1).trace x.2) := by
  unfold varying Field.trace Quad.dx Quad.dy
  fun_prop

theorem rational_dense (x : Rates) : ∃ᶠ r in 𝓝 x, RationalRates (networkAt r) := by
  have h : DenseRange (Pi.map (fun _ : Fin 8 => (fun t : ℚ => (t : ℝ)))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  apply (mem_closure_iff_frequently.mp (h x)).mono
  rintro _ ⟨r,rfl⟩ a ha
  simp only [networkAt,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

end PositiveCycles.Examples
