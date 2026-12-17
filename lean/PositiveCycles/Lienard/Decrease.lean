/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Chord
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The three matches for which the signed flux decreases -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

namespace Arc
variable {L : Side} (f g : Arc L) {t s e : ℝ}

theorem vertical (hq : L.σ * f.Q t < 0) (hx : g.x s = f.x t)
    (hz : f.z t ≠ g.z s) (e : ℝ) : f.first g t s + f.second g t s * e < 0 := by
  simp only [first,second,hx,sub_self,mul_zero,zero_mul,add_zero]
  rw [show L.σ * exp (f.H t) * (f.r t * f.Q t) =
      exp (f.H t) * f.r t * (L.σ * f.Q t) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (exp_pos _) (f.speed _)) hq)
    (J_pos _ hz)

theorem horizontal (ht : t ∈ Ioo f.a f.b) (hs : s ∈ Ioo g.a g.b)
    (hx : f.x t < g.x s) (hz : g.z s = f.z t)
    (he : g.r s * L.B (g.x s) * e = f.r t * L.B (f.x t)) :
    f.first g t s + f.second g t s * e < 0 := by
  have hT := L.tangent f.c (f.strip t ht) (g.strip s hs) hx.ne
  have hJ : J f.c (f.z t) (g.z s) = 0 := by simp [J,hz]
  have hn := neg_neg_of_pos (mul_pos
    (mul_pos (mul_pos (exp_pos (f.H t)) (mul_pos (f.speed t) (L.pos _ (f.strip t ht))))
      (V_pos f.c (g.z s))) hT)
  convert hn using 1
  unfold first second Q
  rw [hJ,L.q_eq _ (f.strip t ht)]
  linear_combination L.σ * exp (f.H t) * V f.c (g.z s) *
    (L.R f.c (f.x t) - L.R f.c (g.x s)) * he

theorem same_level (ht : t ∈ Ioo f.a f.b) (hs : s ∈ Ioo f.a f.b)
    (hx : f.x t < f.x s) (hz : f.z t ≠ f.z s)
    (ht' : L.σ * f.Q t < 0) (hs' : 0 < L.σ * f.Q s)
    (he : f.r s * f.Q s * e = f.r t * f.Q t) :
    f.first f t s + f.second f t s * e < 0 := by
  have hT := L.tangent f.c (f.strip s hs) (f.strip t ht) hx.ne'
  have ha : L.σ * (f.r t * f.Q t) < 0 := by
    rw [mul_left_comm]; exact mul_neg_of_pos_of_neg (f.speed _) ht'
  have hb : 0 < L.σ * (f.r s * f.Q s) := by
    rw [mul_left_comm]; exact mul_pos (f.speed _) hs'
  have he' : e < 0 := by
    have hi : L.σ * (f.r s * f.Q s) * e < 0 := by rw [mul_assoc,he]; exact ha
    exact neg_of_mul_neg_right hi hb.le
  have h₁ := mul_neg_of_neg_of_pos ha (J_pos f.c hz)
  have h₂ := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (f.speed s) (L.pos _ (f.strip s hs))) (V_pos f.c (f.z s))) he') hT
  have hn := mul_neg_of_pos_of_neg (exp_pos (f.H t)) (add_neg h₁ h₂)
  convert hn using 1
  unfold first second
  have hq : f.Q s = (L.p (f.x s) - f.c) * L.B (f.x s) := L.q_eq _ (f.strip s hs)
  rw [hq] at he
  linear_combination -L.σ * exp (f.H t) * V f.c (f.z s) *
    (L.G (f.x s) - L.G (f.x t)) * he

theorem junction (ht : t ∈ Ioo f.a f.b) (hs : s ∈ Ioo g.a g.b)
    (hq : f.c = L.p (f.x t)) (hne : f.x t ≠ g.x s) :
    f.second g t s < 0 := by
  have hd := sub_neg.mpr (L.minimum (f.strip t ht) (g.strip s hs) hne)
  rw [← hq] at hd
  have hn := mul_neg_of_pos_of_neg (mul_pos
    (mul_pos (exp_pos (f.H t)) (mul_pos (g.speed s) (L.pos _ (g.strip s hs))))
    (V_pos f.c (g.z s))) hd
  convert hn using 1
  unfold second
  ring

end Arc

end Lienard
end PositiveCycles
