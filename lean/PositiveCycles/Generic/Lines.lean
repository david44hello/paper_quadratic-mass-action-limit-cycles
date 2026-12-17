/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Factors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A line parameter and quadratic restrictions -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

namespace Cut

def direction (l : Cut) : Z := (l.v,-l.u)
def through (l : Cut) (z : Z) (t : ℂ) : Z := z + t • l.direction

theorem direction_ne (l : Cut) : l.direction ≠ 0 := by
  intro h
  rcases l.proper with hu|hv
  · exact (neg_ne_zero.mpr hu) (congrArg Prod.snd h)
  · exact hv (congrArg Prod.fst h)

theorem base (l : Cut) : ∃ z, l.eval z = 0 := by
  rcases l.proper with hu|hv
  · exact ⟨(-l.w/l.u,0),by simp [eval,mul_div_cancel₀ _ hu]⟩
  · exact ⟨(0,-l.w/l.v),by simp [eval,mul_div_cancel₀ _ hv]⟩

theorem along (l : Cut) (z : Z) (t : ℂ) : l.eval (l.through z t) = l.eval z := by
  simp only [eval,through,direction,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem param {l : Cut} {z x : Z} (hz : l.eval z = 0) (hx : l.eval x = 0) :
    ∃ t, x = l.through z t := by
  unfold eval at hz hx
  rcases l.proper with hu|hv
  · refine ⟨(z.2-x.2)/l.u,?_⟩
    apply Prod.ext <;> simp only [through,direction,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
    · linear_combination hx - hz
    · ring
  · refine ⟨(x.1-z.1)/l.v,?_⟩
    apply Prod.ext <;> simp only [through,direction,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
    · ring
    · linear_combination hx - hz

theorem inj (l : Cut) (z : Z) : Function.Injective (l.through z) := by
  intro a b he
  exact smul_left_injective ℂ l.direction_ne (add_left_cancel he)

end Cut

def dot (v w : Z) : ℂ := v.1*w.1 + v.2*w.2

theorem wedge_zero {v p q : Z} (hv : v ≠ 0) (hp : dot p v = 0) (hq : dot q v = 0) :
    wedge p q = 0 := by
  unfold dot at hp hq
  unfold wedge
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := fun he => hv (Prod.ext hx he)
    apply (mul_eq_zero.mp _).resolve_left hy
    linear_combination p.1*hq - q.1*hp
  apply (mul_eq_zero.mp _).resolve_left hx
  linear_combination q.2*hp - p.2*hq

namespace Form

theorem along (A : Form ℂ) (z v : Z) (t : ℂ) :
    A.lower (z + t • v) = A.leading v*(t*t) + 2*dot (A.normal z) v*t + A.lower z := by
  simp only [lower,leading,normal,value,act,dot,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem slope (A : Form ℂ) (z v : Z) (t : ℂ) :
    2*dot (A.normal (z + t • v)) v = 2*A.leading v*t + 2*dot (A.normal z) v := by
  simp only [leading,normal,value,act,dot,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem vanishes_along {A : Form ℂ} {z v : Z} (h : ∀ t : ℂ, A.lower (z+t • v) = 0) :
    A.leading v = 0 ∧ dot (A.normal z) v = 0 := by
  have hm (t : ℂ) := (along A z v t).symm.trans (h t)
  constructor
  · linear_combination hm 1 / 2 + hm (-1) / 2 - hm 0
  · linear_combination hm 1 / 4 - hm (-1) / 4

end Form

end Conics
end PositiveCycles
