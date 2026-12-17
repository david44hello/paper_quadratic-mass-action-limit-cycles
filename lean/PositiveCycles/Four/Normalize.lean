/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Pull
public import PositiveCycles.Nests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction of the unrestricted bound to two off-axis occupied foci -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Charts

variable {m : Form} {p q : Point}

theorem Form.axis_eval (m : Form) (y : ℝ) :
    m.field.eval (0,y) = (m.a02*y*(y-1),m.b02*y*(y-1)) := by
  ext <;> simp [field,Field.eval,Quad.eval] <;> ring

theorem Form.off_axis (hp : Focus m.field p) (h₀ : p ≠ 0) (h₁ : p ≠ e₂) :
    p.1 ≠ 0 := by
  obtain ⟨x,y⟩ := p
  change x ≠ 0
  rintro rfl
  have hy : y ≠ 0 := fun h => h₀ (Prod.ext rfl h)
  have hy' : y-1 ≠ 0 := sub_ne_zero.mpr (fun h => h₁ (Prod.ext rfl h))
  have he := hp.1
  rw [Equilibrium,m.axis_eval] at he
  have hh (z : ℝ) (hz : z*y*(y-1) = 0) : z = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hy')).resolve_right hy
  have ha := hh m.a02 (congrArg Prod.fst he)
  have hb := hh m.b02 (congrArg Prod.snd he)
  have hd := Form.pos_det hp
  simp [field,Field.det,Quad.dx,Quad.dy,ha,hb] at hd

def Normalized : Prop :=
  ∀ (m : Form) (p q : Point), p.1 ≠ 0 → q.1 ≠ 0 → p ≠ q →
    Occupied m.field p → Occupied m.field q → (Nest m.field p).Subsingleton

theorem normalize (h : Normalized) : FourBound := by
  intro f p q hfour hpq hp hq
  obtain ⟨w,v,hw,hv,hwv,hpw,hpv,hqw,hqv⟩ :=
    others hfour hp.focus_direct.1 hq.focus_direct.1 hpq
  obtain ⟨L,hL⟩ := axis_change (v-w) (sub_ne_zero.mpr hwv.symm)
  let e := frame L w
  have he₀ : e 0 = w := by change w + L 0 = w; rw [map_zero,add_zero]
  have he₁ : e e₂ = v := by change w + L e₂ = v; rw [hL,add_comm,sub_add_cancel]
  have he (z : Point) (hz : Equilibrium f (e z)) : Equilibrium (pull L w 1 f) z := by
    rw [Equilibrium,pull_eval,show f.eval (w+L z) = 0 from hz,map_zero,smul_zero]
  obtain ⟨m,hm⟩ := of_zeros (he 0 (he₀.symm ▸ hw)) (he e₂ (he₁.symm ▸ hv))
  have hn {z : Point} {C : Orbit} (hc : C ∈ Nest f z) :
      e.symm '' C ∈ Nest m.field (e.symm z) := by
    rw [hm]
    exact pull_nest L w f hc
  have ho {z : Point} (hz : Occupied f z) : Occupied m.field (e.symm z) := by
    obtain ⟨C,hc⟩ := hz
    exact ⟨_,hn hc⟩
  have hx {z : Point} (hz : Occupied f z) (hzw : z ≠ w) (hzv : z ≠ v) :
      (e.symm z).1 ≠ 0 := by
    apply Form.off_axis (ho hz).focus_direct
    · rwa [ne_eq,Homeomorph.symm_apply_eq,he₀]
    · rwa [ne_eq,Homeomorph.symm_apply_eq,he₁]
  intro C hc D hd
  exact (image_injective.mpr e.symm.injective)
    (h m _ _ (hx hp hpw hpv) (hx hq hqw hqv) (e.symm.injective.ne hpq)
      (ho hp) (ho hq) (hn hc) (hn hd))

end Four
end PositiveCycles
