/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.WholeGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Counting cycles by the unique top height of the actual image -/

@[expose] public section
noncomputable section
namespace PositiveCycles.GraphFrame
open Set Filter Topology Plane Cherkas Escape

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

theorem at_focus (hz : z = p ∨ z = q) : z.1 = p.1 ∨ z.1 = q.1 :=
  hz.imp (congrArg Prod.fst) (congrArg Prod.fst)

def peak (f : Field) (z : Point) (C : Orbit) :=
  primitive f z.1 - sInf (heights f (chart f '' C))

theorem peak_data (hf : Canonical f p q) (hz : z = p ∨ z = q) (hc : C ∈ Nest f z) :
    IsLeast (heights f (chart f '' C)) (primitive f z.1 - peak f z C) ∧
    ∃ h x y, Branch f z.1 1 (chart f '' C) (primitive f z.1 - peak f z C) h x ∧
      Branch f z.1 (-1) (chart f '' C) (primitive f z.1 - peak f z C) h y := by
  obtain ⟨l,h,x,y,hx,hy,hl,_⟩ :=
    GraphFrame.both_branches hf (at_focus hz) (circuit hf hc)
  rw [peak,sub_sub_cancel,hl.csInf_eq]
  exact ⟨hl,h,x,y,hx,hy⟩

theorem apart (hf : Canonical f p q) (hc : C ∈ Nest f z) (hd : D ∈ Nest f z)
    (hn : C ≠ D) : Disjoint (chart f '' C) (chart f '' D) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have heq := chart_injective (avoids hf hd.1.1 hy) he
  exact disjoint_left.mp (hc.1.1.disjoint hd.1.1 hn) hx (heq ▸ hy)

theorem peak_hit (hf : Canonical f p q) (hz : z = p ∨ z = q) (hc : C ∈ Nest f z) :
    (z.1,-peak f z C) ∈ chart f '' C := by
  obtain ⟨_,h,x,_,hx,_⟩ := peak_data hf hz hc
  have hu := hx.path _ (left_mem_Icc.mpr hx.length.le)
  rw [hx.start,point,sub_right_comm,sub_self,zero_sub] at hu
  exact hu

theorem peak_inj (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    InjOn (peak f z) (Nest f z) := by
  intro C hc D hd he
  by_contra hn
  have h := peak_hit hf hz hc
  rw [he] at h
  exact disjoint_left.mp (apart hf hc hd hn) h (peak_hit hf hz hd)

theorem peak_image (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    peak f z '' Nest f z = tops f z := by
  ext L
  constructor
  · rintro ⟨C,hc,rfl⟩
    exact ⟨C,hc,(peak_data hf hz hc).1⟩
  rintro ⟨C,hc,hh⟩
  have he := (peak_data hf hz hc).1.unique hh
  exact ⟨C,hc,by linarith only [he]⟩

theorem top_count (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    (tops f z).Finite ↔ (Nest f z).Finite := by
  rw [← peak_image hf hz]
  exact finite_image_iff (peak_inj hf hz)

end PositiveCycles.GraphFrame
