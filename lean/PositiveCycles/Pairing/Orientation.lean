/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Match
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # Choosing consistent signs for both halves of the Liénard strip -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

structure Orientation (l a r : ℝ) (F g : ℝ → ℝ) where
  strip : Strip l a r F g
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  initial : σ * deriv F a < 0
  left : StrictMonoOn (fun u => σ * ratio F g u) (Ioo l a)
  right : StrictMonoOn (fun u => σ * ratio F g u) (Ioo a r)

variable {l a r : ℝ} {F g : ℝ → ℝ}

theorem orient (h : Strip l a r F g) : Nonempty (Orientation l a r F g) := by
  rcases h.monotonicity with ⟨hn,ha,hb⟩|⟨hp,ha,hb⟩
  · exact ⟨⟨h,1,Or.inl rfl,by simpa using hn,by simpa using ha,by simpa using hb⟩⟩
  refine ⟨⟨h,-1,Or.inr rfl,by simpa using hp,?_,?_⟩⟩
  · intro u hu v hv huv
    simpa using neg_lt_neg (ha hu hv huv)
  · intro u hu v hv huv
    simpa using neg_lt_neg (hb hu hv huv)

namespace Orientation

variable (o : Orientation l a r F g) {x : ℝ}

theorem in_plus (hx : x ∈ Ioo (l-a) (r-a)) : a+x ∈ Ioo l r :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem in_minus (hx : x ∈ Ioo (a-r) (a-l)) : a-x ∈ Ioo l r :=
  ⟨by linarith [hx.2],by linarith [hx.1]⟩

include o

theorem dF {u : ℝ} (hu : u ∈ Ioo l r) : HasDerivAt F (deriv F u) u :=
  ((o.strip.smoothF.differentiableOn one_ne_zero u hu).differentiableAt
    (isOpen_Ioo.mem_nhds hu)).hasDerivAt

theorem plus_deriv (hx : a+x ∈ Ioo l r) :
    deriv (fun s => F (a+s)) x = deriv F (a+x) := by
  simpa using! ((o.dF hx).comp x ((hasDerivAt_id' x).const_add a)).deriv

theorem minus_deriv (hx : a-x ∈ Ioo l r) :
    deriv (fun s => F (a-s)) x = -deriv F (a-x) := by
  simpa using! ((o.dF hx).comp x ((hasDerivAt_id' x).const_sub a)).deriv

theorem plus_ratio (hx : a+x ∈ Ioo l r) :
    ratio (fun s => F (a+s)) (fun s => g (a+s)) x = ratio F g (a+x) := by
  rw [ratio,o.plus_deriv hx,ratio]

theorem minus_ratio (hx : a-x ∈ Ioo l r) :
    ratio (fun s => F (a-s)) (fun s => -g (a-s)) x = ratio F g (a-x) := by
  rw [ratio,o.minus_deriv hx,ratio,neg_div_neg_eq]

end Orientation

end Lienard.Pairing
end PositiveCycles
