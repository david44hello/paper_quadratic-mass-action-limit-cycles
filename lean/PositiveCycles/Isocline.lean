/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.DistributionCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A separating straight isocline from the two Jacobian signs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

def Line.negate (l : Line) : Line := ⟨-l.a, -l.b, -l.c⟩
def Line.exchange (l : Line) : Line := ⟨l.b, l.a, l.c⟩

@[simp] theorem Line.negate_eval (l : Line) (x : Point) : l.negate.eval x = -l.eval x := by
  simp [Line.negate, Line.eval, Line.linear]
  ring

@[simp] theorem Line.exchange_eval (l : Line) (x : Point) : l.exchange.eval x = l.eval x.swap := by
  simp [Line.exchange, Line.eval, Line.linear, add_comm]

structure Isocline (f : Field) (p q : Point) where
  w : Point
  through : Line
  divider : Line
  nonzero : w ≠ 0
  proper : through.proper
  left : through.eval p = 0
  right : through.eval q = 0
  pos : 0 < divider.eval p
  neg : divider.eval q < 0
  factor : ∀ z, cross (f.eval z) w = through.eval z * divider.eval z

variable {f : Field} {p q : Point}

def Isocline.reverse (I : Isocline f p q) : Isocline f q p where
  w := -I.w
  through := I.through
  divider := I.divider.negate
  nonzero := neg_ne_zero.mpr I.nonzero
  proper := I.proper
  left := I.right
  right := I.left
  pos := by rw [Line.negate_eval]; exact neg_pos.mpr I.neg
  neg := by rw [Line.negate_eval]; exact neg_neg_of_pos I.pos
  factor z := by
    rw [Line.negate_eval, mul_neg, ← I.factor]
    simp [cross]
    ring

def Isocline.exchange (I : Isocline f p q) : Isocline f.exchange p.swap q.swap where
  w := -I.w.swap
  through := I.through.exchange
  divider := I.divider.exchange
  nonzero := neg_ne_zero.mpr (fun he => I.nonzero (congrArg Prod.swap he))
  proper := Or.symm I.proper
  left := by simpa using I.left
  right := by simpa using I.right
  pos := by simpa using I.pos
  neg := by simpa using I.neg
  factor z := by
    rw [Line.exchange_eval, Line.exchange_eval, ← I.factor, Field.exchange_eval]
    simp [cross]
    ring

theorem Isocline.divider_proper (I : Isocline f p q) : I.divider.proper := by
  by_contra hn
  unfold Line.proper at hn
  push Not at hn
  have hlt := I.neg.trans I.pos
  simp [Line.eval, Line.linear, hn.1, hn.2] at hlt

theorem isocline_ordered (ha : p.1 < q.1) (hc : p.1*q.2 ≤ p.2*q.1)
    (hp : Equilibrium f p) (hq : Equilibrium f q) (dp : 0 < f.det p) (dq : 0 < f.det q) :
    Nonempty (Isocline f p q) := by
  obtain ⟨h, c, _, he, he'⟩ := line_coords ha hc
  have H : Chord f p.1 q.1 h c := ⟨ha, by rwa [he], by rwa [he']⟩
  obtain ⟨hl, hr⟩ := H.separates (by rwa [he]) (by rwa [he'])
  rw [he] at hl
  rw [he'] at hr
  refine ⟨⟨(f.P.top (1,h), f.Q.top (1,h)), offset h c, (second f h c).negate,
    ?_, Or.inr one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro hw
    have hA : f.P.top (1,h) = 0 := congrArg Prod.fst hw
    have hB : f.Q.top (1,h) = 0 := congrArg Prod.snd hw
    simp [second, Line.eval, Line.linear, hA, hB] at hl
  · exact he ▸ offset_axis h c p.1
  · exact he' ▸ offset_axis h c q.1
  · rw [Line.negate_eval]
    exact neg_pos.mpr hl
  · rw [Line.negate_eval]
    exact neg_neg_of_pos hr
  · intro z
    rw [Line.negate_eval, mul_neg, ← H.factor]
    simp only [cross, Field.eval]
    ring

theorem isocline_exists (hp : Positive p) (hq : Positive q) (hne : p ≠ q)
    (ep : Equilibrium f p) (eq : Equilibrium f q) (dp : 0 < f.det p) (dq : 0 < f.det q) :
    Nonempty (Isocline f p q) := by
  have ep' := (equilibrium_exchange f p.swap).mpr ep
  have eq' := (equilibrium_exchange f q.swap).mpr eq
  have dp' : 0 < f.exchange.det p.swap := by rwa [Field.exchange_det, Prod.swap_swap]
  have dq' : 0 < f.exchange.det q.swap := by rwa [Field.exchange_det, Prod.swap_swap]
  rcases coord_order hp hq hne with h | h | h | h
  · exact isocline_ordered h.1 h.2 ep eq dp dq
  · obtain ⟨I⟩ := isocline_ordered h.1 h.2 eq ep dq dp
    exact ⟨I.reverse⟩
  · obtain ⟨I⟩ := isocline_ordered h.1 h.2 ep' eq' dp' dq'
    exact ⟨I.exchange⟩
  · obtain ⟨I⟩ := isocline_ordered h.1 h.2 eq' ep' dq' dp'
    exact ⟨I.reverse.exchange⟩

end PositiveCycles
