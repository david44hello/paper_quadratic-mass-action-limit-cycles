/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Choices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Finite coverage and uniqueness of primitive column representatives -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

set_option maxHeartbeats 800000 in
theorem cover : ∀ i : Site, ∀ x y : Fin 4, x.val+y.val ≤ 3 →
    ∃ p ∈ source i :: choices i, ∃ k : Fin 3,
      let n : ℤ := k.val+1
      let v := reaction i p
      reaction i (x.val,y.val) = (n*v.1,n*v.2) := by
  decide +kernel

theorem admissible : ∀ i : Site, ∀ p ∈ choices i, p ≠ source i ∧ p.1+p.2 ≤ 3 := by
  decide +kernel

theorem symmetric : ∀ i : Site, ∀ p ∈ choices (swap i), p.swap ∈ choices i := by
  decide +kernel

theorem distinct : ∀ i : Site, (choices i).Nodup := by decide +kernel

def dot (v w : Z) := v.1*w.1 + v.2*w.2

set_option maxHeartbeats 800000 in
theorem unique_direction : ∀ i : Site, ∀ p ∈ choices i, ∀ q ∈ choices i, p ≠ q →
    det (reaction i p) (reaction i q) ≠ 0 ∨ dot (reaction i p) (reaction i q) < 0 := by
  decide +kernel

variable {d e : Diagram} {i : Site} {p : Complex}

def Primitive (d : Diagram) := ∀ i, d i ∈ source i :: choices i

theorem real_reaction (i : Site) (p : Complex) : real (reaction i p) = delta i p := by
  simp [real,reaction,delta]

theorem delta_eq : delta i p = 0 ↔ p = source i := by
  simp [delta,Prod.ext_iff,sub_eq_zero]

theorem active_ne : i ∈ active d ↔ column d i ≠ 0 := by
  simp only [active_iff,column,ne_eq,delta_eq]

theorem Primitive.mem (h : Primitive d) (hi : i ∈ active d) : d i ∈ choices i :=
  (List.mem_cons.mp (h i)).resolve_left (active_iff.mp hi)

theorem Primitive.small (h : Primitive d) (i : Site) : (d i).1+(d i).2 ≤ 3 := by
  rcases List.mem_cons.mp (h i) with he|he
  · rw [he]
    exact (source_bound i).trans (by decide)
  exact (admissible i _ he).2

theorem Primitive.flip (h : Primitive d) : Primitive (exchange d) := by
  intro i
  rcases List.mem_cons.mp (h (swap i)) with he|he
  · simp [exchange,he,source_swap]
  exact List.mem_cons.mpr (.inr (symmetric i _ he))

theorem choose_primitive (hd : Valid d) : ∃ e, Primitive e ∧ Rays e d := by
  have h (i : Site) : ∃ p ∈ source i :: choices i, ∃ k : ℝ, 0 < k ∧ column d i = k • delta i p := by
    have hb := hd.2 i
    obtain ⟨p,hp,k,hk⟩ := cover i ⟨(d i).1,by omega⟩ ⟨(d i).2,by omega⟩ hb
    change reaction i (d i) = _ at hk
    refine ⟨p,hp,(k.val:ℝ)+1,by positivity,?_⟩
    rw [column,← real_reaction,← real_reaction,hk]
    simp [real]
  choose e hp hk using h
  exact ⟨e,hp,hk⟩

end Census
end PositiveCycles
