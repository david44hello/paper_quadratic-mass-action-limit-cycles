/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Pivot
public import PositiveCycles.Generic.Binary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Singular conics with all principal minors zero -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

namespace Form

variable {A B : Form ℂ} {z : HPoint}

structure Small (A : Form ℂ) : Prop where
  zero : A.det = 0
  front : A.minor = 0
  middle : A.rot.minor = 0
  last : A.rot.rot.minor = 0

theorem Small.rotate (h : Small A) : Small A.rot :=
  ⟨by rw [det_rot,h.zero],h.middle,h.last,h.front⟩

theorem Small.off (h : Small A) : A.b*A.d-A.a*A.e = 0 := by
  have hs : (A.b*A.d-A.a*A.e)^2 = A.minor*A.rot.rot.minor - A.a*A.det := by
    simp only [minor,rot,det]
    ring
  simpa only [h.front,h.zero,mul_zero,zero_mul,sub_zero,sq_eq_zero_iff] using hs

theorem Small.mixed_zero (h : Small A) (B : Form ℂ) : A.mixed B = 0 := by
  have he₁ : A.d*A.e-A.b*A.g = 0 := by
    simpa [rot,mul_comm] using h.rotate.rotate.off
  have he₂ : A.b*A.e-A.c*A.d = 0 := by simpa [rot,mul_comm] using h.rotate.off
  have hm : A.a*A.g-A.d^2 = 0 := by simpa [rot,minor,mul_comm] using h.last
  rw [mixed,h.off,he₁,he₂,hm,show A.a*A.c-A.b^2 = 0 from h.front,
    show A.c*A.g-A.e^2 = 0 from h.middle]
  ring

theorem isotropic (B : Form ℂ) (u v : HPoint) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ B.value (s • u + t • v) = 0 := by
  obtain ⟨s,t,hst,he⟩ := binary_zero (B.value u) (B.value (u+v)-B.value u-B.value v) (B.value v)
  refine ⟨s,t,hst,?_⟩
  simp only [value,act,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he ⊢
  linear_combination he

theorem Small.hit_of_first (h : Small A) (ha : A.a ≠ 0) (B : Form ℂ) : A.NullHit B := by
  obtain ⟨s,t,hst,hb⟩ := isotropic B (-A.b,A.a,0) (-A.d,0,A.a)
  refine ⟨_,?_,?_,hb⟩
  · intro he
    rcases hst with hs|ht
    · apply mul_ne_zero hs ha
      simpa using congrArg (fun z => z.2.1) he
    · apply mul_ne_zero ht ha
      simpa using congrArg (fun z => z.2.2) he
  have h₁ : A.a*A.c-A.b^2 = 0 := h.front
  have h₂ : A.g*A.a-A.d^2 = 0 := h.last
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp [act]
  · ring
  · linear_combination s*h₁ - t*h.off
  · linear_combination t*h₂ - s*h.off

theorem Small.hit (h : Small A) (B : Form ℂ) : A.NullHit B := by
  by_cases ha : A.a = 0
  · by_cases hc : A.c = 0
    · by_cases hg : A.g = 0
      · have hb : A.b = 0 := by simpa [minor,ha] using h.front
        have hd : A.d = 0 := by simpa [minor,rot,ha] using h.last
        have he : A.e = 0 := by simpa [minor,rot,hc] using h.middle
        obtain ⟨s,t,hst,hv⟩ := isotropic B (1,0,0) (0,1,0)
        refine ⟨_,?_,?_,hv⟩
        · simp only [ne_eq] at hst ⊢
          simpa [Prod.mk_eq_zero] using fun hs => hst.resolve_left (not_not.mpr hs)
        · simp [act,ha,hb,hc,hd,he,hg,Prod.mk_eq_zero]
      exact (null_rot _ _).mp ((null_rot _ _).mp (h.rotate.rotate.hit_of_first hg _))
    exact (null_rot _ _).mp (h.rotate.hit_of_first hc _)
  exact h.hit_of_first ha B

theorem null_iff (A B : Form ℂ) : A.NullHit B ↔ A.det = 0 ∧ A.mixed B = 0 := by
  by_cases h₁ : A.minor = 0
  · by_cases h₂ : A.rot.minor = 0
    · by_cases h₃ : A.rot.rot.minor = 0
      · have hs (hd : A.det = 0) : Small A := ⟨hd,h₁,h₂,h₃⟩
        constructor
        · rintro ⟨z,hz,ha,_⟩
          have hd := det_of_null hz ha
          exact ⟨hd,(hs hd).mixed_zero _⟩
        exact fun h => (hs h.1).hit _
      simpa only [null_rot,det_rot,mixed_rot] using (pivot_iff (B := B.rot.rot) h₃)
    simpa only [null_rot,det_rot,mixed_rot] using (pivot_iff (B := B.rot) h₂)
  exact pivot_iff h₁

end Form

end Conics
end PositiveCycles
