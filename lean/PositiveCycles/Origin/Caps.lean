/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Wedge
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tighter linear bounds and the horizontal cap at the uppermost point -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

variable {C : Orbit} {z : Point} {m u : ℝ}

def lead (m : ℝ) := 1+(10-song.M)*m-song.c*m^2-m^3
def mid (m u : ℝ) := 1-m*song.lam+m^2-(song.M+song.c*m+2*m^2)*u

theorem barrier (hc : C ∈ Nest song.field 0) (hz : z ∈ C) (hm : 0 ≤ m) (hu : 0 < u)
    (ha : 0 < lead m) (hd : (mid m u)^2 < 4*lead m*(m*u*(1-u))) :
    z.2 < u + m*z.1 := by
  let l : Line := ⟨-m,1,-u⟩
  have pos (x : Point) (hx : l.eval x = 0) : 0 < l.linear (song.field.eval x) := by
    have hy : x.2 = u + m*x.1 := by
      simp only [l,Line.eval,Line.linear] at hx
      linarith
    have he : l.linear (song.field.eval x) =
        lead m*x.1^2 + mid m u*x.1 + m*u*(1-u) := by
      rw [Far.field]
      simp only [l,Line.linear,Far.P,Far.Q,hy,lead,mid]
      ring
    rw [he]
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*lead m by positivity)
    linarith only [hd,sq_nonneg (2*lead m*x.1+mid m u)]
  obtain ⟨x,hx,he⟩ := horizontal hc.2.2
  have hn : l.eval (x,0) < 0 := by
    simp only [l,Line.eval,Line.linear]
    linarith [mul_nonneg hm hx.le]
  suffices hh : l.eval z < 0 by
    simp only [l,Line.eval,Line.linear] at hh
    linarith
  by_contra! hp
  obtain ⟨γ,T,hγ,rfl⟩ := hc.1.1
  obtain ⟨s,hs⟩ := he
  obtain ⟨t,rfl⟩ := hz
  have hv := l.continuous_eval.comp hγ.continuous
  obtain ⟨a,ha⟩ := intermediate_value_univ s t hv
    (show (0:ℝ) ∈ Icc (l.eval (γ s)) (l.eval (γ t)) from ⟨by rw [hs]; exact hn.le,hp⟩)
  obtain ⟨⟨t',hh,ht⟩,_⟩ := Slices.both_signs hv (hγ.2.1.comp l.eval) hγ.1 ha
    (fun s => l.derivative (hγ.2.2.1 s)) (fun _ he => (pos _ he).ne')
  exact ht.not_gt (pos _ hh)

theorem cap (hc : C ∈ Nest song.field 0) (hz : z ∈ C) : z.2 < 19/500 + (1/25)*z.1 := by
  apply barrier hc hz <;> norm_num [lead,mid,song]

theorem west_cap (hc : C ∈ Nest song.field 0) (hz : z ∈ C) : z.2 < 99/2500 + (13/200)*z.1 := by
  apply barrier hc hz <;> norm_num [lead,mid,song]

theorem height (hc : C ∈ Nest song.field 0) (hz : z ∈ C) : z.2 < 19/500 := by
  obtain ⟨p,hp,hmax⟩ := hc.1.1.compact.exists_isMaxOn hc.1.1.nonempty continuous_snd.continuousOn
  obtain ⟨γ,h₀,hγ,hd⟩ := hc.1.1.rebase hp
  have hm : IsLocalMax (fun t => (γ t).2) 0 := by
    apply Eventually.of_forall
    intro t
    change (γ t).2 ≤ (γ 0).2
    rw [h₀]
    exact hmax (hγ ▸ mem_range_self t)
  have he := hm.hasDerivAt_eq_zero (Examples.vel_snd (hd 0))
  rw [h₀,Far.field] at he
  have hx := (mul_eq_zero.mp (show p.1*w p = 0 from he)).resolve_right (w_pos hc hp).ne'
  exact lt_of_le_of_lt (hmax hz) (by simpa [hx] using cap hc hp)

end Charts.Origin
end PositiveCycles
