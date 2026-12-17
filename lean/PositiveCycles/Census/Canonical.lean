/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Exchange
import Mathlib.Tactic.FinCases

/-! # A unique species orientation including fixed diagrams -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

variable {d e : Diagram}

theorem digit {u v : Complex} {x y : ℕ} (hu : u.1+u.2 ≤ 3) (hv : v.1+v.2 ≤ 3)
    (he : number u + 16*x = number v + 16*y) : u = v ∧ x = y := by
  unfold number at he
  obtain ⟨a,b⟩ := u
  obtain ⟨c,f⟩ := v
  simp only [Prod.mk.injEq] at *
  have hxy : x = y := by omega
  subst y
  have hac : a = c := by omega
  exact ⟨⟨hac,by omega⟩,rfl⟩

theorem code_eq (hd : Primitive d) (he : Primitive e) (hc : code d = code e) : d = e := by
  unfold code at hc
  obtain ⟨h₀,h⟩ := digit (hd.small 0) (he.small 0) hc
  obtain ⟨h₁,h⟩ := digit (hd.small 1) (he.small 1) h
  obtain ⟨h₂,h⟩ := digit (hd.small 2) (he.small 2) h
  obtain ⟨h₃,h⟩ := digit (hd.small 3) (he.small 3) h
  obtain ⟨h₄,h⟩ := digit (hd.small 4) (he.small 4) h
  have h₅ := (digit (x := 0) (y := 0) (hd.small 5) (he.small 5) (by simpa using h)).1
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

theorem canonical (hd : Primitive d) (he : Primitive e)
    (hs : selected d = true) (ht : selected e = true) (h : Class d = Class e) : d = e := by
  rcases class_eq.mp h with hr|hr
  · exact hr.unique hd he
  obtain rfl := hr.unique hd.flip he
  simp only [selected,decide_eq_true_eq,exchange_twice] at hs ht
  exact code_eq hd hd.flip (le_antisymm hs ht)

theorem representative {c : Set (Set Field)} (hc : c ∈ Population) :
    ∃ d, Primitive d ∧ selected d = true ∧ Eligible d ∧ Class d = c := by
  obtain ⟨d,h,rfl⟩ := hc
  obtain ⟨e,hp,hr⟩ := choose_primitive h.1
  have he := hr.reverse.transfer h hp
  have hh : Class e = Class d := class_eq.mpr (.inl hr)
  rcases le_total (code e) (code (exchange e)) with hd|hd
  · exact ⟨e,hp,decide_eq_true hd,he,hh⟩
  · exact ⟨exchange e,hp.flip,by simpa only [selected,exchange_twice,decide_eq_true_eq] using hd,
      flip_eligible he,(same_class _).trans hh⟩

end Census
end PositiveCycles
