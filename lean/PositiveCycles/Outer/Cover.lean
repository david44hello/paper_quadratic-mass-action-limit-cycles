/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Cones
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Covering the region in the scaled coordinates X = 5x and v = y − 1 -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

theorem Good.at_point {A B : Vec} (h : Good A B axis) {X v : ℝ}
    (hx : X ≠ 0 ∨ v ≠ 0) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : a • A + b • B + c • axis = (X,v,1)) : 0 < gap X v 1 := by
  have hpos : 0 < a ∨ 0 < b := by
    rcases ha.eq_or_lt with h₁|h₁
    · rcases hb.eq_or_lt with h₂|h₂
      · rw [← h₁,← h₂,zero_smul,zero_smul,zero_add,zero_add] at hp
        have he := congrArg Prod.fst hp
        have he' := congrArg (fun z : Vec => z.2.1) hp
        simp only [axis,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero] at he he'
        exact (hx.elim (fun h => h he.symm) (fun h => h he'.symm)).elim
      exact Or.inr h₂
    exact Or.inl h₁
  have hh := h a b c ha hb hc hpos
  rw [hp] at hh
  exact hh

theorem cover (h₁ : Good r1 r2 axis) (h₂ : Good r2 r3 axis) (h₃ : Good r3 r4 axis)
    (h₄ : Good r4 r5 axis) (h₅ : Good r5 r1 axis) (p : Point) (hp : area p) :
    0 < gap (5*p.1) (p.2-1) 1 := by
  obtain ⟨hh,ht,hm,hn⟩ := hp
  let X := 5*p.1
  let v := p.2-1
  have hx : X ≠ 0 ∨ v ≠ 0 := by
    by_cases h : X = 0
    · right
      intro h'
      apply hn
      exact Prod.ext (show p.1 = 0 by unfold X at h; linarith) (sub_eq_zero.mp h')
    exact Or.inl h
  rcases le_total X 0 with h|h
  · rcases le_total 0 v with hu|hu
    · apply h₂.at_point hx v (-X) 1 hu (neg_nonneg.mpr h) zero_le_one
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,axis,r2,r3] <;> ring
    · apply h₃.at_point hx (-X) (-v) (1 + 24*v/23) (neg_nonneg.mpr h)
        (neg_nonneg.mpr hu) (by unfold v; linarith)
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,axis,r3,r4] <;> ring
  rcases le_total (X/125) v with hu|hu
  · apply h₁.at_point hx X (v-X/125) 1 h (sub_nonneg.mpr hu) zero_le_one
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,axis,r1,r2] <;> ring
  rcases le_total v (-19*X/25) with hv|hv
  · apply h₄.at_point hx (-19*X/25-v) X (1+24*(v-X/150)/23)
      (sub_nonneg.mpr hv) h (by unfold v X; linarith)
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,axis,r4,r5] <;> ring
  · apply h₅.at_point hx ((X-125*v)/96) ((95*X+125*v)/96) (1-X/120+25*v/24)
      (by linarith) (by linarith) (by unfold X v; linarith)
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,axis,r5,r1] <;> ring

end Charts.Outer
end PositiveCycles
