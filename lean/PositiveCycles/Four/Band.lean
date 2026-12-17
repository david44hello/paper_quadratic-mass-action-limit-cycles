/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Sides
public import PositiveCycles.Four.Ratio
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A common open slope interval with one simple restoring zero -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

theorem thicken_interval {I U : Set ℝ} (h : IsCompact I) (hi : IsPreconnected I)
    (hne : I.Nonempty) (hu : IsOpen U) (hsub : I ⊆ U) :
    ∃ l r, I ⊆ Ioo l r ∧ Ioo l r ⊆ U := by
  obtain ⟨x,hx⟩ := h.exists_isLeast hne
  obtain ⟨y,hy⟩ := h.exists_isGreatest hne
  obtain ⟨l,_,hl,hl'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds (hsub hx.1))
  obtain ⟨_,r,hr,hr'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds (hsub hy.1))
  refine ⟨l,r,fun _ hz => ⟨hl.1.trans_le (hx.2 hz),(hy.2 hz).trans_lt hr.2⟩,?_⟩
  intro z hz
  rcases lt_or_ge z x with ha|ha
  · exact hl' ⟨hz.1,ha.trans hl.2⟩
  rcases lt_or_ge y z with hb|hb
  · exact hr' ⟨hr.1.trans hb,hz.2⟩
  exact hsub (hi.Icc_subset hx.1 hy.1 ⟨ha,hb⟩)

namespace Form

variable {m : Form} {p q : Point} {S T : Orbit} {a b x u : ℝ} {I : Set ℝ}

theorem restoring (ha : m.D a = 0) (hb : m.D b = 0) (hab : a ≠ b)
    (hd : 0 < x*m.D' a) (hi : IsPreconnected I) (hia : a ∈ I) (hib : b ∉ I)
    (hu : u ∈ I) (hne : u ≠ a) : 0 < (u-a)*m.D u*x := by
  let k := fun v => m.D' a + (v-a)*m.D₂
  have he (v : ℝ) : m.D v = (v-a)*k v := by
    rw [m.D_expansion a v,ha]
    unfold k
    ring
  have hkb : k b = 0 :=
    (mul_eq_zero.mp ((he b).symm.trans hb)).resolve_left (sub_ne_zero.mpr hab.symm)
  have hk : 0 < x*k u := by
    by_contra! h
    have h' : 0 < x*k a := by simpa [k] using hd
    have hc : Continuous (fun v => x*k v) := by unfold k; fun_prop
    obtain ⟨v,hv,hv'⟩ := hi.intermediate_value hu hia hc.continuousOn
      (show (0:ℝ) ∈ Icc (x*k u) (x*k a) from ⟨h,h'.le⟩)
    have hvb : v ≠ b := fun hvb => hib (hvb ▸ hv)
    have hkv := (mul_eq_zero.mp hv').resolve_left (mul_ne_zero_iff.mp hd.ne').1
    have hz : (v-b)*m.D₂ = 0 := by
      unfold k at hkv hkb
      linear_combination hkv - hkb
    have h₂ := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hvb)
    exact (mul_ne_zero_iff.mp hd.ne').2 (by simpa [k,h₂] using hkb)
  rw [he u]
  convert mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hk using 1
  ring

theorem focus_root (hp : p.1 ≠ 0) (hf : Focus m.field p) :
    m.D (slope p) = 0 ∧ 0 < p.1*m.D' (slope p) := by
  have hh : Equilibrium m.field (p.1,p.1*slope p) := by rw [recover_point hp]; exact hf.1
  refine ⟨m.slope_root hp hh,?_⟩
  rw [← m.det_at_zero hp hh,recover_point hp]
  exact pos_det hf

end Form

structure Band (m : Form) (p : Point) (l r : ℝ) : Prop where
  off : p.1 ≠ 0
  focus : Focus m.field p
  mem : slope p ∈ Ioo l r
  regular : ∀ u ∈ Ioo l r, m.B u ≠ 0
  restores : ∀ u ∈ Ioo l r, u ≠ slope p → 0 < (u-slope p)*m.D u*p.1

variable {m : Form} {p q : Point} {S T V : Orbit}

theorem common_band (hs : S ∈ Nest m.field p) (ht : T ∈ Nest m.field p)
    (hv : V ∈ Nest m.field q) (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) (hpq : p ≠ q) :
    ∃ l r, Band m p l r ∧ proj S ⊆ Ioo l r ∧ proj T ⊆ Ioo l r := by
  let U := {u | m.B u ≠ 0} ∩ {u | u ≠ slope q}
  have hu : IsOpen U := (isOpen_ne_fun (by unfold Form.B Form.J; fun_prop) continuous_const).inter
    isOpen_ne
  have hU {C : Orbit} (hc : C ∈ Nest m.field p) : proj C ⊆ U := by
    intro u hz
    refine ⟨Form.B_ne hc hp hz,?_⟩
    rintro (rfl : u = slope q)
    exact disjoint_left.mp (Form.separated hc hv hp hq hpq) hz (focus_mem hv hq)
  have hi := IsPreconnected.union _ (focus_mem hs hp) (focus_mem ht hp)
    (proj_connected hs hp) (proj_connected ht hp)
  obtain ⟨l,r,h₁,h₂⟩ := thicken_interval ((proj_compact hs hp).union (proj_compact ht hp))
    hi ⟨_,Or.inl (focus_mem hs hp)⟩ hu (union_subset (hU hs) (hU ht))
  have hia := h₁ (Or.inl (focus_mem hs hp))
  have hib : slope q ∉ Ioo l r := fun h => (h₂ h).2 rfl
  have hf := (unique_focus hs.1.1).2 _ hs.2
  have hg := (unique_focus hv.1.1).2 _ hv.2
  have hab : slope p ≠ slope q := fun e => hib (e ▸ hia)
  obtain ⟨ha,hd⟩ := Form.focus_root hp hf
  exact ⟨l,r,⟨hp,hf,hia,fun _ h => (h₂ h).1,fun _ h =>
    Form.restoring ha (Form.focus_root hq hg).1 hab hd isPreconnected_Ioo hia hib h⟩,
    subset_union_left.trans h₁,subset_union_right.trans h₁⟩

end Four
end PositiveCycles
