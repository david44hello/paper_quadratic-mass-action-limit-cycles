/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Shifted.Confinement
import Mathlib.Tactic.Linarith

/-! # Fresh endpoints around a chosen sign-changing zero -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Shifted

open SignChange

variable {f g : Field} {C U A : Orbit} {p : Point} {s : ℝ} {W : ReturnWindow f C p U}

theorem Near.sign (h : Near W g s) {t : ℝ} (ht : t ∈ Ioo (-W.r) W.r)
    (hne : W.D g t ≠ 0) : ∀ᶠ k in 𝓝 g, 0 < W.D g t * W.D k t :=
  (continuousAt_const.mul (h.2.2.1 _ (Ioo_subset_Icc_self ht))).eventually
    (lt_mem_nhds (mul_self_pos.mpr hne))

theorem Near.persist (h : Near W g s) (hz : Changes (W.D g) s)
    (ha : Realizes W g univ s A) : PersistsAt W g s A := by
  intro V ho hv ε hε
  obtain ⟨G,hG,I,hI,hsub⟩ := mem_nhds_prod_iff.mp (h.confine ha ho hv)
  have he : Ioo (s-ε) (s+ε) ∈ 𝓝 s :=
    Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)
  obtain ⟨l,u,hs,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hI (inter_mem (isOpen_Ioo.mem_nhds h.1) he))
  obtain ⟨_,m,hleft,hright⟩ := hz
  have ht : ∀ᶠ y in 𝓝 s, y ∈ Ioo l u := Ioo_mem_nhds hs.1 hs.2
  obtain ⟨a,h₁,h₂,h₃⟩ := (hleft.and
    ((ht.filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin)).exists
  obtain ⟨b,h₄,h₅,h₆⟩ := (hright.and
    ((ht.filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin)).exists
  have hab : a < b := lt_trans (show a < s from h₃) h₆
  have ha' := (hi h₂).2
  have hb' := (hi h₅).2
  have hinc : Icc a b ⊆ Ioo l u :=
    fun _ hv => ⟨lt_of_lt_of_le h₂.1 hv.1,lt_of_le_of_lt hv.2 h₅.2⟩
  have hin : Icc a b ⊆ Ioo (-W.r) W.r := fun _ hh => (hi (hinc hh)).2.1
  have hsign := SignChange.opposite h₁ h₄
  refine ⟨a,b,ha'.2.1,h₃,h₆,hb'.2.2,hin,hsign,?_⟩
  filter_upwards [hG,h.2.2.2.1,h.sign ha'.1 (left_ne_zero_of_mul hsign.ne),
    h.sign hb'.1 (right_ne_zero_of_mul hsign.ne)] with k hk hret hka hkb
  have hp := product_keep hka hkb
  have hk' := ((mul_pos_iff.mp hp).resolve_left (fun he => hsign.not_gt he.1)).2
  have hm := hin.trans Ioo_subset_Icc_self
  have hd : AnalyticOnNhd ℝ (W.D k) (Icc a b) := fun t ht => hret.1 t (hm ht)
  obtain ⟨t,ht,hchange⟩ := between hab hd hk'
  refine ⟨hka,hkb,hk',hd,fun t htm => hret.2 t (hm htm),t,ht,hchange,?_⟩
  exact hsub (a := (k,t)) ⟨hk,(hi (hinc (Ioo_subset_Icc_self ht))).1⟩ hchange.1

end Shifted
end PositiveCycles
