/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.SpinDirections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Compactness of the possible extrema bounds every angular rate along every cycle -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Spin
open Set Filter Topology Plane Focal Real

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

theorem rates {K : Set Point} (hk : IsCompact K) (hz : z ∈ K) (hf : Focus f z)
    (hr : ∀ w ∈ K, Equilibrium f w → w = z) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ C ∈ Nest f z, C ⊆ K → ∀ w ∈ C, |rate f z w| ∈ Icc m M := by
  have hd := compact_dirs hk f z
  have he := (lift_cont f z K).abs
  have hp (u) (hu : u ∈ directions f z K) : 0 < |lifted f z u| :=
    abs_pos.mpr (lift_ne hf hr hu)
  have hn : (directions f z K).Nonempty := by
    refine ⟨(z,((1,0):Point)),⟨hz,?_⟩,?_,?_⟩
    · simp [Prod.norm_def]
    · simp
    · simp [critical,cross,radiusSq]
  obtain ⟨x,hx,hmin⟩ := hd.exists_isMinOn hn he
  obtain ⟨y,hy,hmax⟩ := hd.exists_isMaxOn hn he
  refine ⟨_,_,hp x hx,hp y hy,?_⟩
  intro C hc hsub w hw
  have ho (u) (hu : u ∈ C) : u ≠ z := fun h => hc.2.2.1 (h ▸ hu)
  have ha := ((rate_cont f z).mono (show C ⊆ {u | u ≠ z} from fun _ => ho _)).abs
  have hb (u) (hu : u ∈ C) (hu' : IsExtrOn (fun v => |rate f z v|) C u) :
      |rate f z u| ∈ Icc |lifted f z x| |lifted f z y| := by
    have hv := dir_mem (hsub hu) (ho u hu) (extremal hc hu hu')
    rw [← lift_eq hf.1 (ho u hu) hv.2.1]
    exact ⟨hmin hv,hmax hv⟩
  obtain ⟨a,ha',hl⟩ := hc.1.1.compact.exists_isMinOn ⟨w,hw⟩ ha
  obtain ⟨b,hb',hr'⟩ := hc.1.1.compact.exists_isMaxOn ⟨w,hw⟩ ha
  exact ⟨(hb a ha' (Or.inl hl)).1.trans (hl hw), (hr' hw).trans (hb b hb' (Or.inr hr')).2⟩

end PositiveCycles.Spin
