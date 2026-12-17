/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Maximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Recover the full nest inside one compact subset of the open half-plane -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Envelope
open Set Filter Topology Plane Cherkas Escape GraphFrame Profiles Real

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

def recoverX (c : Coord f a) (w : Point) := Profiles.X a (c.e.symm w.1)

def recover (c : Coord f a) (w : Point) : Point :=
  (recoverX c w,((c.profile w.1-w.2)/H f (recoverX c w)-1)/recoverX c w)

theorem recover_cont (c : Coord f a) : Continuous (recover c) := by
  have hx : Continuous (recoverX c) :=
    (show Continuous (Profiles.X a) by unfold Profiles.X; fun_prop).comp
      (c.e.symm.continuous.comp continuous_fst)
  have hn (w : Point) : recoverX c w ≠ 0 := X_ne c.nz _
  have hh : Continuous (fun w => H f (recoverX c w)) :=
    continuous_iff_continuousAt.mpr fun w => (H_deriv f (hn w)).continuousAt.comp hx.continuousAt
  have hp : Continuous c.profile := continuous_iff_continuousAt.mpr fun t =>
    (c.hd t).continuousAt
  exact hx.prodMk (((((hp.comp continuous_fst).sub continuous_snd).div hh
    (fun w => (H_pos _ (hn w)).ne')).sub continuous_const).div hx hn)

theorem recover_eq (c : Coord f a) {w : Point} {t : ℝ} (he : Profiles.X a t = w.1) :
    recover c (signed f a t, vertical f a (chart f w)) = w := by
  have hn : w.1 ≠ 0 := he ▸ X_ne c.nz t
  have hh := (H_pos f hn).ne'
  have hx : recoverX c (signed f a t, vertical f a (chart f w)) = w.1 := by
    simp only [recoverX,c.unsign,he]
  refine Prod.ext hx ?_
  simp only [recover,recoverX,Coord.profile,c.unsign,he,vertical,chart]
  field_simp
  ring

theorem compact_nest (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (ho : Occupied f z) (hb : 0 < f.Q.xy) (he : Balance.atZero f ≠ Balance.atInfinity f) :
    ∃ K : Set Point, IsCompact K ∧ z ∈ K ∧ (∀ w ∈ K, 0 < z.1*w.1) ∧
      ∀ C ∈ Nest f z, C ⊆ K := by
  obtain ⟨M,hm,hM⟩ := vertical_bound hf hz ho hb he
  obtain ⟨B,hb',hB⟩ := potential_bound hf hz ho hb he
  obtain ⟨c⟩ := coordinate hf hz ho hb
  let R := √(2*B)
  let box := Icc (-R) R ×ˢ Icc (-M) M
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  refine ⟨insert z (recover c '' box),(hk.image (recover_cont c)).insert _,
    mem_insert _ _,?_,?_⟩
  · rintro w (rfl|⟨y,_,rfl⟩)
    · exact mul_self_pos.mpr c.nz
    exact X_side c.nz _
  intro C hc w hw
  have ha := same_side hf hc.1.1 hc.2.2 hw
  obtain ⟨t,ht⟩ := Coord.at_abscissa ha
  have hs : |signed f z.1 t| ≤ R := by
    have hh : U f z.1 t ≤ R := by
      rw [U,radius,ht]
      exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hB _ hc w hw) (by norm_num))
    have hu : 0 ≤ U f z.1 t := sqrt_nonneg _
    unfold signed
    split <;> simpa [abs_of_nonneg hu] using hh
  exact Or.inr ⟨(signed f z.1 t,vertical f z.1 (chart f w)),⟨abs_le.mp hs,abs_le.mp (hM C hc _ (mem_image_of_mem _ hw))⟩,
    recover_eq c ht⟩

end PositiveCycles.Envelope
