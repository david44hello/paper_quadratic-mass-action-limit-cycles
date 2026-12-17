/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Reflect
import Mathlib.Tactic.Linarith

/-! # Reduction of general Liénard comparison to the exclusion of matched arcs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

variable {l a r : ℝ} {F g u z rate v w speed : ℝ → ℝ} {T S : ℝ}

theorem of_disjoint (hs : Strip l a r F g) (hf : Curve l a r F g u z rate T)
    (hg : Curve l a r F g v w speed S) (hd : ¬ ∃ t s, u t = v s ∧ z t = w s) :
    Matched := by
  obtain ⟨o⟩ := orient hs
  refine matched_of_loops o.opposing (o.forward hf) (o.forward hg) (o.backward hf) (o.backward hg)
    ?_ ?_ (o.same_heights hf) (o.same_heights hg)
  · rw [disjoint_left]
    rintro _ ⟨t,rfl⟩ ⟨s,he⟩
    have hu : u t - a = v s - a := congrArg Prod.fst he.symm
    exact hd ⟨t,s,by linarith only [hu],congrArg Prod.snd he.symm⟩
  · rw [disjoint_left]
    rintro _ ⟨t,rfl⟩ ⟨s,he⟩
    have hu : a - u (0-t) = a - v (0-s) := congrArg Prod.fst he.symm
    exact hd ⟨0-t,0-s,by linarith only [hu],congrArg Prod.snd he.symm⟩

end Lienard.Pairing

theorem Lienard.comparison_of_not_matched (h : ¬ Lienard.Matched) : Lienard.Comparison := by
  intro l a r F g hs u z rate T hf v w speed S hg
  by_contra hd
  exact h (Lienard.Pairing.of_disjoint hs hf hg hd)

end PositiveCycles
