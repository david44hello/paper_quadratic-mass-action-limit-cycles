/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local.SlopeSign
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! # The three return zeros exhaust the small horizontal section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

variable {s t : ℝ}

theorem same_first (hs : s ∈ starts) (ht : t ∈ starts)
    (hz : displacement s = 0) (hw : displacement t = 0) (h₁ : s ≤ 1/10^60)
    (h₂ : t ≤ 1/10^60) : s = t := by
  have hi : Ioc (0:ℝ) (1/10^60) ⊆ starts :=
    fun _ hu => ⟨hu.1,hu.2.trans_lt (by norm_num)⟩
  exact unique_up ordConnected_Ioc (analytic_displacement.continuousOn.mono hi)
    (fun _ hu h => up_first (hi hu) h hu.2) ⟨hs.1,h₁⟩ ⟨ht.1,h₂⟩ hz hw

theorem same_middle (hz : displacement s = 0) (hw : displacement t = 0)
    (h₁ : s ∈ Icc (1/10^60:ℝ) (1/10^15)) (h₂ : t ∈ Icc (1/10^60:ℝ) (1/10^15)) : s = t := by
  have hi : Icc (1/10^60:ℝ) (1/10^15) ⊆ starts :=
    fun _ hu => ⟨lt_of_lt_of_le (by norm_num) hu.1,hu.2.trans_lt (by norm_num)⟩
  exact unique_up (d := fun x => -displacement x) ordConnected_Icc
    (analytic_displacement.continuousOn.mono hi).neg
    (fun _ hu h => down_middle (hi hu) (neg_eq_zero.mp h) hu.1 hu.2)
    h₁ h₂ (neg_eq_zero.mpr hz) (neg_eq_zero.mpr hw)

theorem same_last (hs : s ∈ starts) (ht : t ∈ starts)
    (hz : displacement s = 0) (hw : displacement t = 0) (h₁ : 1/10^15 ≤ s)
    (h₂ : 1/10^15 ≤ t) : s = t := by
  have hi : Ico (1/10^15:ℝ) (2/10^6) ⊆ starts :=
    fun _ hu => ⟨lt_of_lt_of_le (by norm_num) hu.1,hu.2⟩
  exact unique_up ordConnected_Ico (analytic_displacement.continuousOn.mono hi)
    (fun _ hu h => up_last (hi hu) h hu.1) ⟨h₁,hs.2⟩ ⟨h₂,ht.2⟩ hz hw

def zone (x : ℝ) : Fin 3 := if x ≤ 1/10^60 then 0 else if x ≤ 1/10^15 then 1 else 2

theorem same_zone (hs : s ∈ starts) (ht : t ∈ starts)
    (hz : displacement s = 0) (hw : displacement t = 0) (he : zone s = zone t) : s = t := by
  unfold zone at he
  split_ifs at he <;> try norm_num at he
  · exact same_first hs ht hz hw (by assumption) (by assumption)
  · apply same_middle hz hw <;> constructor <;> linarith
  · apply same_last hs ht hz hw <;> linarith

theorem exhaustive {v : Fin 3 → ℝ} (hi : Function.Injective v)
    (hv : ∀ i, v i ∈ starts ∧ IsolatedZero displacement (v i))
    (hs : s ∈ starts) (hz : displacement s = 0) : ∃ i, v i = s := by
  have hin : Function.Injective (zone ∘ v) := fun i j h =>
    hi (same_zone (hv i).1 (hv j).1 (hv i).2.1 (hv j).2.1 h)
  obtain ⟨i,he⟩ := Finite.surjective_of_injective hin (zone s)
  exact ⟨i,same_zone (hv i).1 hs (hv i).2.1 hz he⟩

end Charts.Local
end PositiveCycles
