/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Chart
public import PositiveCycles.InvariantBranch.Factors
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The linear coordinate when the damping zero lies farther from the invariant line -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Examples
variable {f : Field} {a t : ℝ}

theorem straight (hn : Normal f) (ha : a ≠ 0) (he : Equilibrium f (a,0))
    (ht : damping f t = 0) (hp : 0 < rest f a t) (hb : 1 < t/a) (hc : f.Q.xy*a ≠ 0) :
    Nonempty (Chart f a) := by
  let c := f.Q.xy*a
  have hc' : c ≠ 0 := hc
  let m : Model := ⟨t/a,-f.Q.yy,rest f a t/c^2,-a^2*f.Q.xx/c^2,hb,
    div_pos hp (sq_pos_of_ne_zero hc')⟩
  have h (x : ℝ) : m.h (x/a) = rest f a x/c^2 := by
    simp only [m,Model.h,rest]
    field_simp
    ring
  obtain ⟨σ,hσ,hs⟩ := orient c hc'
  refine ⟨⟨m,fun z => z.1/a,fun z => z.2/c,fun _ => c,fun _ hz => ratio_pos hz,?_,
    ⟨σ,hσ,fun _ _ => hs⟩,?_,div_self ha,zero_div _,?_⟩⟩
  · intro z _ hz
    rw [h]
    exact div_pos hz (sq_pos_of_ne_zero hc')
  · intro z w _ _ hx hy
    exact Prod.ext ((div_left_inj' ha).mp hx) ((div_left_inj' hc').mp hy)
  · intro γ u _ hd
    constructor
    · convert! (vel_fst hd).div_const a using 1
      simp only [Field.eval]
      rw [hn]
      field_simp
    · convert! (vel_snd hd).div_const c using 1
      change c * m.vertical ((γ u).1/a) ((γ u).2/c) = f.Q.eval (γ u)/c
      rw [second ha he, right_damping ha ht,Model.vertical,h]
      change c * (-((γ u).1/a-1)*(rest f a (γ u).1/c^2) +
        ((γ u).1/a-t/a)*((γ u).2/c) - -f.Q.yy*((γ u).2/c)^2) =
        (-((γ u).1/a-1)*rest f a (γ u).1+c*((γ u).1/a-t/a)*(γ u).2+f.Q.yy*(γ u).2^2)/c
      field_simp
      ring

end InvariantBranch
end PositiveCycles
