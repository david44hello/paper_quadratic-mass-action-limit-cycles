/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Canonical
public import PositiveCycles.Plane.Coefficients

/-! # From two persistent pairs to Cherkas normal form -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

namespace Selected

variable {m : Form} {u : ℝ} (s : Selected m u)

theorem persistence {p : Point} (h : PairPersists m.field p) : PairPersists s.system (s.map p) := by
  have hh := pull_persistence s.L.symm (s.L.symm (-(origin m u))) h
  have he : (frame s.L.symm (s.L.symm (-(origin m u)))).symm p = s.map p := by
    rw [frame_back,LinearEquiv.symm_symm,map_sub,LinearEquiv.apply_symm_apply,sub_neg_eq_add,add_comm]
    rfl
  rw [he] at hh
  exact hh

theorem singular (z : Point) : Equilibrium s.system (s.map z) ↔ Equilibrium m.field z := by
  rw [Equilibrium,s.eval_eq,Equilibrium]
  exact s.L.map_eq_zero_iff

theorem only (z : Point) (hz : Equilibrium s.system z) : z = s.map 0 ∨ z = s.map e₂ := by
  obtain ⟨v,rfl⟩ := s.map.surjective z
  rcases only_pair s.data.left s.data.right s.data.normal s.data.positive.ne' s.disc v
      ((s.singular v).mp hz) with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sides : (s.map 0).1 * (s.map e₂).1 < 0 := by
  rw [s.map_eq,s.map_eq]
  simp only [e₂,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,zero_sub,div_mul_div_comm]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr s.between.1)
    (sub_pos.mpr s.between.2)) (mul_self_pos.mpr s.scale_ne)

theorem normalized : Canonical s.system (s.map 0) (s.map e₂) ∨
    Canonical s.system (s.map e₂) (s.map 0) := by
  have hp := (s.singular 0).mpr s.data.left
  have hq := (s.singular e₂).mpr s.data.right
  rcases mul_neg_iff.mp s.sides with hh|hh
  · exact Or.inr ⟨s.first,s.xx,s.yy,hq,hp,hh.symm,fun z hz => (s.only z hz).symm⟩
  · exact Or.inl ⟨s.first,s.xx,s.yy,hp,hq,hh,s.only⟩

end Selected

theorem canonical_suffices (ex : CanonicalExclusion) : DirectionExclusion := by
  intro m u _ _ hu hj hb hp hq
  obtain ⟨n,s,hp',hq'⟩ := select_direction hu hj hb hp hq
  have h₁ := s.persistence hp'
  have h₂ := s.persistence hq'
  rcases s.normalized with h|h
  · exact ex _ _ _ h h₁ h₂
  · exact ex _ _ _ h h₂ h₁

theorem of_canonical (ex : CanonicalExclusion) : PlaneBound :=
  reduce (generic_suffices (direction_suffices (canonical_suffices ex)))

end Plane
end PositiveCycles
