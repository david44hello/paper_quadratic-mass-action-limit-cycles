/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.NoLine
public import PositiveCycles.Intersections
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The equation of an invariant line and its affine cofactor -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

def Invariant (f : Field) (l : Line) : Prop :=
  ∀ z, l.eval z = 0 → l.linear (f.eval z) = 0

def AtMostOne (f : Field) : Prop :=
  {C : Orbit | LimitCycle f C}.Subsingleton

variable {f : Field} {l m : Line}

def slopeLine (q : Quad) (n : Point) (l : Line) : Line :=
  ⟨2*q.xx*n.1+q.xy*n.2-l.a*q.top n,
   q.xy*n.1+2*q.yy*n.2-l.b*q.top n,
   q.x*n.1+q.y*n.2-l.c*q.top n⟩

theorem slope_identity (q : Quad) (n : Point) (l : Line) (z : Point) :
    q.eval (z + (-l.eval z) • n) =
      q.eval z - l.eval z * (slopeLine q n l).eval z := by
  rw [q.along]
  simp only [slopeLine,Line.eval,Line.linear,Quad.slope,Quad.dx,Quad.dy]
  ring

def combination (l p q : Line) : Line :=
  ⟨l.a*p.a+l.b*q.a,l.a*p.b+l.b*q.b,l.a*p.c+l.b*q.c⟩

theorem cofactor (hl : l.proper) (hi : Invariant f l) :
    ∃ m : Line, ∀ z, l.linear (f.eval z) = l.eval z * m.eval z := by
  obtain ⟨n,hn⟩ := Examples.ChordZero.normal_one hl
  refine ⟨combination l (slopeLine f.P n l) (slopeLine f.Q n l),fun z => ?_⟩
  have hh := hi (z + (-l.eval z) • n) (by rw [Line.eval_step,hn,mul_one,add_neg_cancel])
  simp only [Field.eval,Line.linear,slope_identity] at hh
  simp only [Field.eval,Line.linear,Line.eval,combination] at hh ⊢
  linear_combination hh

/-- Dependent linear parts would give an invariant parallel line through
the enclosed equilibrium. A periodic image must meet that line. -/
theorem independent {p : Point} {S : Orbit} (hl : l.proper)
    (hm : ∀ z, l.linear (f.eval z) = l.eval z * m.eval z)
    (hs : PeriodicOrbit f S) (hp : Surrounds f S p) (hn : l.eval p ≠ 0) :
    m.linear l.dir ≠ 0 := by
  have hv : l.dir ≠ 0 := by
    intro he
    have ha : l.a = 0 := congrArg Prod.snd he
    have hb : -l.b = 0 := congrArg Prod.fst he
    exact hl.elim (fun h => h ha) (fun h => h (neg_eq_zero.mp hb))
  have hm₀ : m.eval p = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hn
    rw [← hm,show f.eval p = 0 from hp.1]
    simp [Line.linear]
  let L : Line := ⟨l.a,l.b,-l.linear p⟩
  have he : L.eval p = 0 := by simp [L,Line.eval,Line.linear]
  obtain ⟨t,_,ht⟩ := hp.2.hit l.dir hv
  intro hz
  apply Examples.ChordZero.no_invariant_line (l := L) hs hl
    ⟨_,ht,by rw [Line.eval_step,he,show L.linear l.dir = 0 from l.linear_dir,mul_zero,add_zero]⟩
  intro z h
  obtain ⟨r,rfl⟩ := Line.parametrize (l := L) hl he h
  change l.linear (f.eval (p + r • l.dir)) = 0
  rw [hm,Line.eval_step m,hm₀,hz,mul_zero,add_zero,mul_zero]

end InvariantBranch
end PositiveCycles
