/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Crossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Classification via two generating rays of the nonnegative flux cone -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

def mix (l r : Flux) (x y : ℝ) := x • l + y • r

namespace Table

def form (d : Table) (l r : Flux) : Form := ⟨d.Q l,d.Q (l+r)-d.Q l-d.Q r,d.Q r⟩

def Cone (d : Table) (l r : Flux) :=
  ∀ q, d.Good q ↔ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ q = mix l r x y

variable {d : Table} {l r : Flux}

theorem form_eq (d : Table) (l r : Flux) (x y : ℝ) :
    d.Q (mix l r x y) = (d.form l r).F x y := by
  simp only [form,Form.F,Q,mix,add_mul,smul_mul_assoc,map_add,map_smul,
    cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem Cone.good (h : d.Cone l r) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    d.Good (mix l r x y) :=
  (h _).mpr ⟨x,y,hx,hy,rfl⟩

theorem Cone.flat (h : d.Cone l r) (hz : (d.form l r).Zero) : ¬d.HasRegular := by
  rintro ⟨q,hq,hn⟩
  obtain ⟨x,y,_,_,rfl⟩ := (h _).mp hq
  exact hn (by rw [form_eq]; simp [Form.F,hz.1,hz.2.1,hz.2.2])

theorem Cone.uniform (h : d.Cone l r) (hn : ¬ (d.form l r).Zero)
    (hu : (d.form l r).Plus ∨ (d.form l r).Minus) :
    d.HasRegular ∧ ¬d.HasSingular := by
  have hh (q) (hq : d.Good q) : d.Q q ≠ 0 := by
    obtain ⟨x,y,hx,hy,rfl⟩ := (h _).mp hq
    rw [form_eq]
    exact Form.nonzero hn hu hx hy
  exact ⟨⟨_,h.good one_pos one_pos,hh _ (h.good one_pos one_pos)⟩,
    fun ⟨q,hq,he⟩ => hh q hq he⟩

theorem separated {x y u v : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hn : ¬ ∃ k : ℝ, 0 < k ∧ mix l r u v = k • mix l r x y) : x*v-y*u ≠ 0 := by
  intro he
  refine hn ⟨u/x,div_pos hu hx,?_⟩
  have h₁ : v = u/x*y := by
    rw [div_mul_eq_mul_div,eq_div_iff hx.ne']
    linarith only [he]
  rw [mix,mix,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hx.ne',← h₁]

theorem Cone.mixed (h : d.Cone l r) (hm : (d.form l r).Mixed) :
    d.HasRegular ∧ d.HasSingular ∧ d.Crosses := by
  obtain ⟨x,y,hx,hy,hn⟩ := hm.signs.1
  obtain ⟨u,v,hu,hv,hz⟩ := hm.zero
  refine ⟨⟨_,h.good hx hy,by rw [form_eq]; exact hn.ne⟩,
    ⟨_,h.good hu hv,by rwa [form_eq]⟩,?_⟩
  intro q w hq hw hs t ht he
  obtain ⟨a,b,ha,hb,rfl⟩ := (h _).mp hq
  obtain ⟨c,e,hc,hd,rfl⟩ := (h _).mp hw
  have hi : blend (mix l r a b) (mix l r c e) t = mix l r ((1-t)*a+t*c) ((1-t)*b+t*e) := by
    funext i
    simp only [blend,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hi,form_eq] at he
  rw [form_eq,form_eq]
  exact hm.crosses ha hb hc hd ht (separated ha hc hs) he

end Table

end Census
end PositiveCycles
