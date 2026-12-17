/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Peaks
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The two full stacks use the same bottom function -/

@[expose] public section
noncomputable section
namespace PositiveCycles.GraphFrame
open Set Filter Topology Plane Cherkas Escape

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {j : ℝ}

theorem order_graphs (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hs : s = 1 ∨ s = -1)
    (hx : Branch f a s C (primitive f a-L) h x)
    (hy : Branch f a s D (primitive f a-N) j y)
    (hd : Disjoint C D) (ho : L < N) :
    h - primitive f a < j - primitive f a ∧
      ∀ t ∈ Icc (-(h-primitive f a)) L, sideMap f a x t < sideMap f a y t := by
  have hn : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hl : primitive f a-N < primitive f a-L := sub_lt_sub_left ho _
  obtain ⟨hh,hx'⟩ := hx.ordered hy hn hd hl
  refine ⟨by linarith only [hh],?_⟩
  intro t ht
  have hi : primitive f a-t ∈ Icc (primitive f a-L) h :=
    ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have hj := Icc_subset_Icc hl.le hh.le hi
  exact radius_strict hf ha hs (hx.side _ hi) (hy.side _ hj) (nonneg hx hi) (hx' _ hi)

theorem as_stack (hf : Canonical f p q) (hz : z = p ∨ z = q) (hs : s = 1 ∨ s = -1)
    (hm : Matches f z.1 s φ)
    {A : ℝ → Orbit} {B : ℝ → ℝ} {X : ℝ → ℝ → ℝ}
    (hc : ∀ L ∈ tops f z, A L ∈ Nest f z)
    (hp : ∀ L ∈ tops f z, peak f z (A L) = L)
    (hx : ∀ L ∈ tops f z,
      Branch f z.1 s (chart f '' A L) (primitive f z.1-L) (B L) (X L)) :
    Stack φ (tops f z) (fun L => B L - primitive f z.1) (fun L => sideMap f z.1 (X L)) := by
  constructor
  · intro L hL
    have h := full_graph hf (at_focus hz) hs hm (hx L hL)
    rwa [sub_sub_cancel] at h
  intro L hL N hN ho
  have hn : A L ≠ A N := by
    intro he
    exact ho.ne ((hp L hL).symm.trans ((congrArg (peak f z) he).trans (hp N hN)))
  exact order_graphs hf (at_focus hz) hs (hx L hL) (hx N hN)
    (apart hf (hc L hL) (hc N hN) hn) ho

theorem actual_stacks (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (hl : Matches f z.1 1 φ) (hr : Matches f z.1 (-1) ψ) :
    ∃ b u v, Stack φ (tops f z) b u ∧ Stack ψ (tops f z) b v := by
  have hw (L : ℝ) (hL : L ∈ tops f z) : ∃ C h x y,
      C ∈ Nest f z ∧ peak f z C = L ∧
      Branch f z.1 1 (chart f '' C) (primitive f z.1-L) h x ∧
      Branch f z.1 (-1) (chart f '' C) (primitive f z.1-L) h y := by
    rw [← peak_image hf hz] at hL
    obtain ⟨C,hc,rfl⟩ := hL
    obtain ⟨_,h,x,y,hx,hy⟩ := peak_data hf hz hc
    exact ⟨C,h,x,y,hc,rfl,hx,hy⟩
  choose! A B X Y H using hw
  have hc := fun L h => (H L h).1
  have hp := fun L h => (H L h).2.1
  exact ⟨_,_,_,as_stack hf hz (Or.inl rfl) hl hc hp (B := B) (X := X)
    (fun L h => (H L h).2.2.1), as_stack hf hz (Or.inr rfl) hr hc hp (B := B) (X := Y)
    (fun L h => (H L h).2.2.2)⟩

theorem bounded_tops (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (hl : Matches f z.1 1 φ) (hr : Matches f z.1 (-1) ψ)
    {P Q : ℝ} (hp : Slope φ P) (hq : Slope ψ Q) (hne : P ≠ Q) (hm : 2 < max P Q) :
    BddAbove (tops f z) := by
  obtain ⟨b,u,v,hu,hv⟩ := actual_stacks hf hz hl hr
  rcases hne.lt_or_gt with h|h
  · rw [max_eq_right h.le] at hm
    exact bounded_ovals hq hp hm h hv hu
  rw [max_eq_left h.le] at hm
  exact bounded_ovals hp hq hm h hu hv

end PositiveCycles.GraphFrame
