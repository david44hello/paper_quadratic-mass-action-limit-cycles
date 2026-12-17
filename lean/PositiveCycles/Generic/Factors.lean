/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Binary
public import PositiveCycles.Generic.Pair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Splitting a singular projective conic into two affine lines -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

structure Cut where
  u : ℂ
  v : ℂ
  w : ℂ
  proper : u ≠ 0 ∨ v ≠ 0

def Cut.eval (l : Cut) (p : Z) := l.u*p.1 + l.v*p.2 + l.w

namespace Form

variable {A B : Form ℂ}

def Splits (A : Form ℂ) :=
  ∃ (l m : Cut) (c : ℂ), c ≠ 0 ∧ ∀ z, c * A.lower z = l.eval z * m.eval z

theorem square_pair {u v w : ℂ} (h : v^2 = u*w) :
    ∃ s t : ℂ, s^2 = u ∧ s*t = v ∧ t^2 = w := by
  obtain ⟨s,rfl⟩ := square_root u
  by_cases hs : s = 0
  · obtain ⟨t,ht⟩ := square_root w
    have hv : v = 0 := by simpa [hs] using h
    exact ⟨s,t,rfl,by rw [hs,hv,zero_mul],ht⟩
  exact ⟨s,v/s,rfl,mul_div_cancel₀ _ hs,by rw [div_pow,h]; field_simp⟩

theorem split_first (ha : A.a ≠ 0) (hd : A.det = 0) : A.Splits := by
  have hs : (A.b*A.d-A.a*A.e)^2 = (A.b^2-A.a*A.c)*(A.d^2-A.a*A.g) := by
    unfold det at hd
    linear_combination -A.a*hd
  obtain ⟨s,t,hu,hv,hw⟩ := square_pair hs
  refine ⟨⟨A.a,A.b-s,A.d-t,Or.inl ha⟩,⟨A.a,A.b+s,A.d+t,Or.inl ha⟩,A.a,ha,?_⟩
  intro z
  simp only [lower,value,act,Cut.eval]
  linear_combination z.2^2*hu + 2*z.2*hv + hw

def flip (A : Form ℂ) : Form ℂ := ⟨A.c,A.b,A.a,A.e,A.d,A.g⟩

theorem split_second (hc : A.c ≠ 0) (hd : A.det = 0) : A.Splits := by
  have hd' : A.flip.det = 0 := by
    simp only [det,flip] at hd ⊢
    linear_combination hd
  obtain ⟨l,m,k,hk,he⟩ := split_first (A := A.flip) hc hd'
  refine ⟨⟨l.v,l.u,l.w,l.proper.symm⟩,⟨m.v,m.u,m.w,m.proper.symm⟩,k,hk,?_⟩
  intro z
  specialize he z.swap
  simp only [lower,value,act,Cut.eval,flip,Prod.fst_swap,Prod.snd_swap] at he ⊢
  linear_combination he

theorem leading_zero (A : Form ℂ) : ∃ v : Z, v ≠ 0 ∧ A.leading v = 0 := by
  obtain ⟨x,y,hxy,he⟩ := binary_zero A.a (2*A.b) A.c
  refine ⟨(x,y),fun h => hxy.elim (fun hx => hx (congrArg Prod.fst h))
    (fun hy => hy (congrArg Prod.snd h)),?_⟩
  simp only [leading,value,act]
  linear_combination he

theorem Regular.split (h : A.Regular B) (hd : A.det = 0) : A.Splits := by
  by_cases ha : A.a = 0
  · by_cases hc : A.c = 0
    · have hb : A.b ≠ 0 := by
        intro hb
        obtain ⟨v,hv,he⟩ := leading_zero B
        exact hv (h.infinity v (by simp [leading,value,act,ha,hb,hc]) he)
      have he : A.b*A.g = 2*A.d*A.e := by
        apply mul_left_cancel₀ hb
        simp only [det,ha,hc] at hd
        linear_combination -hd
      refine ⟨⟨A.b,0,A.e,Or.inl hb⟩,⟨0,2*A.b,2*A.d,Or.inr (mul_ne_zero two_ne_zero hb)⟩,
        A.b,hb,?_⟩
      intro z
      simp only [lower,value,act,Cut.eval,ha,hc]
      linear_combination he
    exact split_second hc hd
  exact split_first ha hd

end Form

end Conics
end PositiveCycles
