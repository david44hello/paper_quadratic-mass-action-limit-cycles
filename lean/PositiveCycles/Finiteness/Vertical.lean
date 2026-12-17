/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.HeightClosed
public import PositiveCycles.Coverage.Rays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Uniform compact containment of every full image in the original half-plane -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Envelope
open Set Filter Topology Plane Cherkas Escape GraphFrame Profiles Real

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

def vertical (f : Field) (a : ℝ) (w : Point) :=
  primitive f a - (w.2 + primitive f w.1)

theorem from_bottom (d : Full φ h L x) {B : ℝ}
    (hb : ∀ t ≥ (0:ℝ), -B ≤ φ t) : h ≤ L+2*B := by
  have hm : MonotoneOn (fun w => Turns.half x w + B*w + w^2/2) (Icc (-h) L) := by
    apply Turns.inc ((d.ch.add (continuousOn_const.mul continuousOn_id)).add
      ((continuousOn_id.pow 2).div_const 2))
    intro w hw
    refine ⟨_,?_,((d.slope _ hw).add ((hasDerivAt_id' w).const_mul B)).add
      (((hasDerivAt_id' w).pow 2).div_const 2)⟩
    have he := hb _ (d.nonneg w (Ioo_subset_Icc_self hw))
    norm_num
    linarith only [he]
  have hs := (neg_neg_of_pos d.bottom).trans d.top
  have he := hm (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs.le
  simp only [Turns.half,d.start,d.tip] at he
  apply (mul_le_mul_iff_left₀ (add_pos d.top d.bottom)).mp
  linarith only [he]

theorem vertical_bound (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (ho : Occupied f z) (hb : 0 < f.Q.xy) (he : Balance.atZero f ≠ Balance.atInfinity f) :
    ∃ M > (0:ℝ), ∀ C ∈ Nest f z, ∀ w ∈ chart f '' C, |vertical f z.1 w| ≤ M := by
  obtain ⟨A,hA⟩ := Profiles.bounded hf hz ho hb he
  obtain ⟨φ,ψ,hl,_,hp,_⟩ := Profiles.profiles hf hz ho hb
  have hP : 0 < (if 0 < z.1 then √(Balance.atZero f) else √(Balance.atInfinity f)) := by
    split
    · exact (by norm_num : (0:ℝ) < 2).trans (at_zero_high hf)
    exact sqrt_pos.mpr (div_pos (sq_pos_of_pos hb)
      (mul_pos (sub_pos.mpr hf.power.2) (neg_pos.mpr hf.leading)))
  obtain ⟨B,hB⟩ := hp.lower_bound hP
  obtain ⟨M,hM⟩ := exists_gt (max 0 (max A (A+2*B)))
  simp only [max_lt_iff] at hM
  refine ⟨M,hM.1,?_⟩
  intro C hc w hw
  have ha := at_focus hz
  obtain ⟨l,h,x,y,hx,_,hmin,hmax⟩ :=
    GraphFrame.both_branches hf ha (circuit hf hc)
  have ht : primitive f z.1-l ∈ tops f z :=
    ⟨C,hc,by rwa [sub_sub_cancel]⟩
  have hu : primitive f z.1-l ≤ A := hA ht
  have hv := from_bottom (full_graph hf ha (Or.inl rfl) hl hx) hB
  have hm : w.2+primitive f w.1 ∈ heights f (chart f '' C) := ⟨w,hw,rfl⟩
  have h₁ : l ≤ w.2+primitive f w.1 := hmin.2 hm
  have h₂ : w.2+primitive f w.1 ≤ h := hmax.2 hm
  rw [vertical,abs_le]
  constructor <;> linarith only [hu,hv,h₁,h₂,hM.2.1,hM.2.2]

theorem linear_majorant (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (ho : Occupied f z) (hb : 0 < f.Q.xy) :
    ∃ K > (0:ℝ), ∀ y, 0 < z.1*y →
      primitive f z.1 - primitive f y ≤ K*radius f z.1 y := by
  obtain ⟨φ,ψ,hl,hr,hp,hq⟩ := Profiles.profiles hf hz ho hb
  obtain ⟨A,hA,ha⟩ := hp.lip
  obtain ⟨B,hB,hb'⟩ := hq.lip
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro y hy
  have hn : 0 ≤ radius f z.1 y := sqrt_nonneg _
  rcases lt_trichotomy y z.1 with h|h|h
  · rw [← hl y hy (by linarith)]
    have he := ha 0 le_rfl _ hn
    rw [hp.zero,sub_zero,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  · simp [h,radius_eq]
  rw [← hr y hy (by linarith)]
  have he := hb' 0 le_rfl _ hn
  rw [hq.zero,sub_zero,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)

end PositiveCycles.Envelope
