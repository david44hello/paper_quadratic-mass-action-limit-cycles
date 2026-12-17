/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Barrier
import Mathlib.Tactic.Ring

/-! # The slope image is a compact interval containing the focus slope -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

def slope (z : Point) := z.2/z.1

def proj (S : Orbit) := slope '' S

variable {m : Form} {p q z : Point} {S T : Orbit}

theorem recover_point (hp : p.1 ≠ 0) : (p.1,p.1*slope p) = p :=
  Prod.ext rfl (mul_div_cancel₀ _ hp)

theorem slope_eq {u : ℝ} (hp : p.1 ≠ 0) : slope p = u ↔ p.2 = p.1*u := by
  rw [slope,div_eq_iff hp,mul_comm]

theorem radius_ne (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) (hz : z ∈ S) :
    z.1 ≠ 0 := (mul_ne_zero_iff.mp (Form.half_plane hs hp z hz).ne').2

theorem slope_cont (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) :
    ContinuousOn slope S :=
  continuous_snd.continuousOn.div continuous_fst.continuousOn
    (fun _ hz => radius_ne hs hp hz)

theorem proj_compact (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) :
    IsCompact (proj S) := hs.1.1.compact.image_of_continuousOn (slope_cont hs hp)

theorem proj_connected (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) :
    IsPreconnected (proj S) := by
  have h : IsPreconnected S := by
    obtain ⟨γ,T,hγ,rfl⟩ := hs.1.1
    exact isPreconnected_range hγ.continuous
  exact h.image _ (slope_cont hs hp)

theorem focus_mem (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) :
    slope p ∈ proj S := by
  obtain ⟨t,_,ht⟩ := hs.2.2.hit (1,slope p) (by simp)
  refine ⟨_,ht,(slope_eq (radius_ne hs hp ht)).mpr ?_⟩
  simp only [Prod.snd_add,Prod.smul_snd,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_one]
  rw [add_mul,show p.1*slope p = p.2 from mul_div_cancel₀ _ hp]

theorem proj_nontrivial (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) :
    ∃ u ∈ proj S, u ≠ slope p := by
  by_contra! hn
  apply Examples.ChordZero.not_flat hs.1.1 (l := ⟨-slope p,1,0⟩) (Or.inr one_ne_zero)
  intro z hz
  have he := hn (slope z) ⟨_,hz,rfl⟩
  simp [Line.eval,Line.linear,(slope_eq (radius_ne hs hp hz)).mp he,mul_comm]

end Four
end PositiveCycles
