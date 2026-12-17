/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Ray
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Select two adjacent crossings without counting their multiplicities -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Slices

variable {f : Field} {C : Orbit} {γ : ℝ → Point} {T : ℝ} {p q : Point}

variable {l : Line}

theorem axis_inj (hl : l.proper) {x y : Point}
    (hx : l.eval x = 0) (hy : l.eval y = 0) (he : axis l x = axis l y) : x = y := by
  have hn : factor l ≠ 0 := by
    intro h
    exact hl.elim (fun h' => h' (congrArg Complex.im h)) (fun h' => h' (congrArg Complex.re h))
  apply plane_injective
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left hn
  apply Complex.ext
  · rw [frame_re, he, sub_self, Complex.zero_re]
  · rw [frame_im, hx, hy, sub_zero, Complex.zero_im]

/-- Take the first crossing of the sign opposite to the leftmost one,
then take the last crossing of the original sign before that point. -/
theorem gap {s : Set Point} {a b : Point → ℝ} (hs : IsCompact s)
    (ha : Continuous a) (hb : Continuous b) (hi : InjOn a s)
    (hn : ∀ x ∈ s, b x ≠ 0) (hm : ∃ x ∈ s, b x < 0) (hp : ∃ y ∈ s, 0 < b y) :
    ∃ (σ : ℝ) (x y : Point), (σ = 1 ∨ σ = -1) ∧ x ∈ s ∧ y ∈ s ∧
      0 < σ*b x ∧ σ*b y < 0 ∧ a x < a y ∧
      ∀ z ∈ s, a z < a y → a z ≤ a x ∧ 0 < σ*b z := by
  obtain ⟨m, hm', hmin⟩ := hs.exists_isMinOn ⟨_, hm.choose_spec.1⟩ ha.continuousOn
  obtain ⟨σ, hσ, hfirst, hother⟩ :
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ*b m ∧ ∃ y ∈ s, σ*b y < 0 := by
    rcases lt_or_gt_of_ne (hn m hm') with h | h
    · obtain ⟨y, hy, hy'⟩ := hp
      exact ⟨-1, Or.inr rfl, by simpa using h, y, hy, by simpa using hy'⟩
    · exact ⟨1, Or.inl rfl, by simpa using h, by simpa using hm⟩
  have hs' : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hb' : Continuous (fun z => σ*b z) := continuous_const.mul hb
  obtain ⟨w, hw, hw'⟩ := hother
  have hk : IsCompact (s ∩ {z | σ*b z ≤ 0}) :=
    hs.inter_right (isClosed_le hb' continuous_const)
  obtain ⟨y, ⟨hy, hny⟩, hlu⟩ := hk.exists_isMinOn ⟨w, hw, hw'.le⟩ ha.continuousOn
  have hneg : σ*b y < 0 := lt_of_le_of_ne hny (mul_ne_zero hs' (hn y hy))
  have hlt {z} (hz : z ∈ s) (hpos : 0 < σ*b z) (hle : a z ≤ a y) : a z < a y := by
    refine hle.lt_of_ne fun he => ?_
    exact hneg.not_gt ((hi hz hy he) ▸ hpos)
  have hsub : IsCompact ((s ∩ {z | 0 ≤ σ*b z}) ∩ {z | a z ≤ a y}) :=
    (hs.inter_right (isClosed_le continuous_const hb')).inter_right (isClosed_le ha continuous_const)
  obtain ⟨x, ⟨⟨hx, hnx⟩, hxy⟩, hr⟩ :=
    hsub.exists_isMaxOn ⟨m, ⟨hm', hfirst.le⟩, hmin hy⟩ ha.continuousOn
  have hpos : 0 < σ*b x := lt_of_le_of_ne hnx (mul_ne_zero hs' (hn x hx)).symm
  refine ⟨σ, x, y, hσ, hx, hy, hpos, hneg, hlt hx hpos hxy, ?_⟩
  intro z hz hzy
  have hz' : 0 < σ*b z := lt_of_not_ge fun hnz => hzy.not_ge (hlu ⟨hz, hnz⟩)
  exact ⟨hr ⟨⟨hz, hz'.le⟩, hzy.le⟩, hz'⟩

theorem chord_inside (hC : PeriodicOrbit f C) (hl : l.proper) {σ : ℝ} {x y : Point}
    (hs : σ = 1 ∨ σ = -1) (hx : x ∈ C) (hx' : l.eval x = 0) (hy' : l.eval y = 0)
    (hxy : axis l x < axis l y)
    (h : ∀ z ∈ C, l.eval z = 0 → axis l z < axis l y →
      axis l z ≤ axis l x ∧ 0 < σ*l.linear (f.eval z))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Inside C ((1-t) • x + t • y) := by
  let z := (1-t) • x + t • y
  have hz : l.eval z = 0 := by
    simp only [z, Line.eval, Line.linear, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx' hy' ⊢
    linear_combination (1-t)*hx' + t*hy'
  have ha : axis l z = (1-t) * axis l x + t * axis l y := by
    simp [z, axis]
    ring
  have h₁ : axis l x < axis l z := by rw [ha]; nlinarith [ht.1]
  have h₂ : axis l z < axis l y := by rw [ha]; nlinarith [ht.2]
  refine left_ray hl hC hs (p := z) (fun hc => h₁.not_ge (h z hc hz h₂).1)
    hz ⟨x, hx, hx', h₁⟩ ?_
  exact fun u hu he hle => (h u hu he (hle.trans h₂)).2

end Slices
end PositiveCycles
