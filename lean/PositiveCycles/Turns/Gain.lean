/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A uniform strict gain before the compressed interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

variable {I J i j m' n n' : ℝ} {l r : ℝ → ℝ}
  {L : Family l T I} {R : Family r T J}

theorem Family.bounded (F : Family k T M) : ∃ K > (0:ℝ), ∀ m ∈ Ioc T M, ∀ t ∈ Icc T m, F.up m t ≤ K := by
  have hl := F.lower
  have hb := (F.curve M ⟨hl,le_rfl⟩).up
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl.le) hb.cont
  refine ⟨F.up M x,(hb.pos _ ⟨le_rfl,hl⟩).trans_le (hmax (left_mem_Icc.mpr hl.le)),?_⟩
  intro m hm t ht
  have he := wing_le (F.curve m hm).up hb hm.2 (fun _ _ => le_rfl) F.toStrip le_rfl ht
  exact he.trans (hmax (show t ∈ Icc T M from ⟨ht.1,ht.2.trans hm.2⟩))

theorem Jump.gain (j : Jump k T M) {K : ℝ} (hK : 0 < K)
    (hk : ∀ m ∈ Ioc T M, ∀ t ∈ Icc T m, j.f.up m t ≤ K)
    (ht : t ∈ Icc T j.i) : j.S t + (t-T)/K ≤ j.S T := by
  have h : AntitoneOn (fun x => j.S x + (x-T)/K) (Icc T j.i) := by
    apply dec (j.cs.add ((continuousOn_id.sub continuousOn_const).div_const _))
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have h₁ := hk _ j.hi x hx'
    have h₂ := hk _ j.hj x ⟨hx'.1,hx'.2.trans j.lt.le⟩
    have h₃ : 1/K ≤ j.A x := by
      have hp := add_pos ((j.f.curve _ j.hj).pu x ⟨hx.1.le,hx.2.trans j.lt⟩)
        ((j.f.curve _ j.hi).pu x (Ioo_subset_Ico_self hx))
      rw [Jump.A,slope,div_le_div_iff₀ hK hp]
      linarith only [h₁,h₂]
    refine ⟨_,?_,(j.ds hx).add (((hasDerivAt_id' x).sub_const T).div_const K)⟩
    linarith only [h₃,j.bp hx']
  simpa using h (left_mem_Icc.mpr j.low.le) ht ht.1

theorem strict_slope {X : Jump l T I} {Y : Jump r T J} (d : Coupled X.f Y.f)
    {K ρ : ℝ} (hK : 0 < K) (hk : ∀ m ∈ Ioc T J, ∀ t ∈ Icc T m, Y.f.up m t ≤ K)
    (hρ : 1 < ρ) (he : ρ*X.i = Y.j)
    (ht : T ≤ b) (hb : b ≤ X.i) (hy : ρ*b < Y.i)
    (hsmall : 8/X.f.c*√(X.j-b) < (ρ*T-T)/K) : X.S T < Y.S T := by
  have h₁ := prefix_bound d hρ he ht hb hy
  have h₂ := (X.bound ⟨ht,hb⟩).trans_lt hsmall
  have h₃ := Y.gain hK hk (show ρ*T ∈ Icc T Y.i from
    ⟨le_mul_of_one_le_left d.pos.le hρ.le,
      ((mul_le_mul_of_nonneg_left ht (zero_lt_one.trans hρ).le).trans hy.le)⟩)
  linarith only [h₁,h₂,h₃]

end Turns
end PositiveCycles
