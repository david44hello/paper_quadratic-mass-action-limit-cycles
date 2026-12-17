/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Opposite
public import PositiveCycles.AffinePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Choosing the normalization axis through the two remaining equilibria -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Charts

variable {f : Field} {p q : Point}

theorem others (h : FourReal f) (hp : Equilibrium f p) (hq : Equilibrium f q) (hpq : p ≠ q) :
    ∃ w v, Equilibrium f w ∧ Equilibrium f v ∧ w ≠ v ∧
      p ≠ w ∧ p ≠ v ∧ q ≠ w ∧ q ≠ v := by
  classical
  obtain ⟨E,hE,he⟩ := h
  have hq' := Finset.mem_erase.mpr ⟨hpq.symm,(he q).mp hq⟩
  have hcard : ((E.erase p).erase q).card = 2 := by
    rw [Finset.card_erase_of_mem hq',Finset.card_erase_of_mem ((he p).mp hp),hE]
  obtain ⟨w,v,hne,hpair⟩ := Finset.card_eq_two.mp hcard
  have hh (z : Point) (hz : z ∈ ({w,v} : Finset Point)) :
      q ≠ z ∧ p ≠ z ∧ Equilibrium f z := by
    rw [← hpair,Finset.mem_erase,Finset.mem_erase] at hz
    exact ⟨hz.1.symm,hz.2.1.symm,(he z).mpr hz.2.2⟩
  obtain ⟨hwq,hwp,hw⟩ := hh w (by simp)
  obtain ⟨hvq,hvp,hv⟩ := hh v (by simp)
  exact ⟨w,v,hw,hv,hne,hwp,hvp,hwq,hvq⟩

theorem axis_change (d : Point) (hd : d ≠ 0) : ∃ L : Change, L e₂ = d := by
  have h : d.1^2 + d.2^2 ≠ 0 := by
    intro h0
    exact hd (Prod.ext (by change d.1 = 0; nlinarith [sq_nonneg d.2])
      (by change d.2 = 0; nlinarith [sq_nonneg d.1]))
  let L : Change := {
    toFun := fun z => (d.2*z.1+d.1*z.2,-d.1*z.1+d.2*z.2)
    invFun := fun z => ((d.2*z.1-d.1*z.2)/(d.1^2+d.2^2),
      (d.1*z.1+d.2*z.2)/(d.1^2+d.2^2))
    map_add' := by intro z t; ext <;> simp <;> ring
    map_smul' := by intro c z; ext <;> simp <;> ring
    left_inv := by intro z; ext <;> dsimp <;> field_simp <;> ring
    right_inv := by intro z; ext <;> dsimp <;> field_simp <;> ring }
  exact ⟨L,by change (d.2*0+d.1*1,-d.1*0+d.2*1) = d; simp⟩

theorem of_zeros (h : Equilibrium f 0) (k : Equilibrium f e₂) :
    ∃ m : Form, m.field = f := by
  obtain ⟨⟨c,x,y,xx,xy,yy⟩,⟨d,s,t,ss,st,tt⟩⟩ := f
  simp [Equilibrium,Field.eval,Quad.eval,e₂,Prod.ext_iff] at h k
  obtain ⟨rfl,rfl⟩ := h
  simp only [zero_add] at k
  obtain ⟨rfl,rfl⟩ := And.intro (eq_neg_of_add_eq_zero_left k.1) (eq_neg_of_add_eq_zero_left k.2)
  exact ⟨⟨x,yy,xx,xy,s,tt,ss,st⟩,rfl⟩

end Four
end PositiveCycles
