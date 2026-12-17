/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Circuit
public import PositiveCycles.Coverage.SingleTurn

/-! # A single periodic traversal as a circuit -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real
open scoped unitInterval

namespace Circuit

theorem of_periodic {γ : ℝ → Point} {T : ℝ} (ht : 0 < T) (hg : Continuous γ)
    (he : γ T = γ 0) :
    ∃ c : Circuit, c.trace ⊆ range γ ∧ ∀ u : Point → ℂ,
      OneTurn (fun t => u (γ t)) T → c.Change u (2*π) := by
  let t' := fun t : I => (t : ℝ) * T
  have ht' : Continuous t' := by unfold t'; fun_prop
  have hm (t) : t' t ∈ Icc 0 T :=
    ⟨mul_nonneg t.2.1 ht.le, mul_le_of_le_one_left ht.le t.2.2⟩
  have h₀ : t' 0 = 0 := by simp [t']
  have h₁ : t' 1 = T := by simp [t']
  let b : C(I,Point) := ⟨fun t => γ (t' t), hg.comp ht'⟩
  let k : C(I,Point) := ⟨fun _ => γ 0, continuous_const⟩
  let c : Circuit := ⟨b, k, k, congrArg γ h₀, (congrArg γ h₁).trans he, rfl⟩
  refine ⟨c, ?_, ?_⟩
  · intro z hz
    rcases hz with (⟨t,rfl⟩ | ⟨t,rfl⟩) | ⟨t,rfl⟩
    · exact ⟨t' t,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨0,rfl⟩
  · rintro u ⟨g,hg',hex,hT⟩
    let G : C(I,ℂ) := ⟨fun t => g (t' t), hg'.comp_continuous ht' hm⟩
    let K : C(I,ℂ) := ⟨fun _ => g 0, continuous_const⟩
    refine ⟨G,K,K,fun t => hex _ (hm t),fun _ => hex _ (left_mem_Icc.mpr ht.le),
      fun _ => hex _ (left_mem_Icc.mpr ht.le), ?_⟩
    rw [add_sub_cancel_right]
    change (g (t' 1) - g (t' 0)).im = 2*π
    rw [h₀,h₁,hT,add_sub_cancel_left]
    simp

end Circuit

end Coverage
end PositiveCycles
