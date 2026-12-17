/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Exclusion
public import PositiveCycles.Plane.Transport
public import PositiveCycles.Cherkas.Side
public import PositiveCycles.ChordInterior
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Every limit cycle of the normal field surrounds the same focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Examples

def rest (f : Field) (a x : ℝ) := -a*(f.Q.x + f.Q.xx*(x+a))

variable {f : Field} {p q : Point} {C D : Orbit} {a : ℝ}

theorem first (hn : Normal f) : f.P = ⟨0,0,0,0,1,0⟩ := by
  have he : f = (⟨⟨0,0,0,0,1,0⟩,f.Q⟩ : Field) := by
    apply Plane.fields_equal
    intro z
    exact Prod.ext ((hn z).trans (by simp [Field.eval,Quad.eval])) rfl
  exact congrArg Field.P he

theorem avoids (hn : Normal f) (hc : PeriodicOrbit f C) {z : Point} (hz : z ∈ C) :
    z.1 ≠ 0 := by
  intro he
  apply ChordZero.no_invariant_line (l := ⟨1,0,0⟩) hc (Or.inl one_ne_zero)
    ⟨z,hz,by simp [Line.eval,Line.linear,he]⟩
  intro w hw
  simp [Line.eval,Line.linear] at hw
  simp [Line.linear,Field.eval,hn w,hw]

theorem side (hn : Normal f) (hc : C ∈ Nest f p) (w : Point) (hw : w ∈ C) :
    0 < p.1*w.1 := by
  obtain ⟨s,_,hs⟩ := hc.2.2.hit (0,1) (by simp)
  let A := p + s • ((0,1) : Point)
  have ha : A.1 = p.1 := by simp [A]
  have hm : 0 < p.1*A.1 := by rw [← ha]; exact mul_self_pos.mpr (avoids hn hc.1.1 hs)
  by_contra! hbad
  have ht : IsPreconnected C := by
    obtain ⟨γ,T,hγ,rfl⟩ := hc.1.1
    exact isPreconnected_range hγ.continuous
  obtain ⟨z,hz,he⟩ := ht.intermediate_value hw hs
    (show Continuous (fun u : Point => p.1*u.1) by fun_prop).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hbad,hm.le⟩)
  exact mul_ne_zero (left_ne_zero_of_mul hm.ne') (avoids hn hc.1.1 hz) he

theorem axis (hn : Normal f) (hc : C ∈ Nest f p) : p.1 ≠ 0 ∧ p.2 = 0 := by
  obtain ⟨z,hz⟩ := hc.1.1.nonempty
  have hp := left_ne_zero_of_mul (side hn hc z hz).ne'
  have he : f.P.eval p = 0 := congrArg Prod.fst hc.2.1
  rw [hn] at he
  exact ⟨hp,(mul_eq_zero.mp he).resolve_left hp⟩

theorem restoring_at (hn : Normal f) (hc : C ∈ Nest f p) :
    0 < -p.1 * f.Q.dx p := by
  have hf := (show Occupied f p from ⟨C,hc⟩).focus_direct
  have hd : 0 < f.det p := by linarith only [hf.2,sq_nonneg (f.trace p)]
  rw [Field.det,first hn] at hd
  simpa [Quad.dx,Quad.dy,(axis hn hc).2] using hd

theorem shared (hn : Normal f) (hc : C ∈ Nest f p) (hd : D ∈ Nest f q) : p = q := by
  by_contra hne
  have hp := (show Occupied f p from ⟨C,hc⟩).focus_direct
  have hq := (show Occupied f q from ⟨D,hd⟩).focus_direct
  have hx := restoring_at hn hc
  have hy := restoring_at hn hd
  rcases focus_opposite hp hq hne with h|h
  · have hu := neg_of_mul_pos_left hx h.1.le
    have hv := pos_of_mul_pos_left hy h.2.le
    exact same_half hn hc hd
      (fun z hz => pos_of_mul_pos_right (side hn hc z hz) (neg_neg_iff_pos.mp hu).le)
      (fun z hz => neg_of_mul_pos_right (side hn hd z hz) (neg_pos.mp hv).le)
  · have hu := pos_of_mul_pos_left hx h.1.le
    have hv := neg_of_mul_pos_left hy h.2.le
    exact same_half hn hd hc
      (fun z hz => pos_of_mul_pos_right (side hn hd z hz) (neg_neg_iff_pos.mp hv).le)
      (fun z hz => neg_of_mul_pos_right (side hn hc z hz) (neg_pos.mp hu).le)

theorem positive_rest (hn : Normal f) (hc : C ∈ Nest f (a,0)) : 0 < rest f a a := by
  convert restoring_at hn hc using 1
  simp only [rest,Quad.dx]
  ring

end InvariantBranch
end PositiveCycles
