/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Transport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Three distinct images in the origin nest -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

theorem distinct {A B : Orbit} {x y : ℝ} (ha : Marked A x) (hb : Marked B y)
    (hy : y < 0) (hne : y < x) : inversion '' A ≠ inversion '' B := by
  intro he
  have hac : inversion (0,y) ∈ inversion '' A := he.symm ▸ mem_image_of_mem inversion hb.2.1
  have hy' := (inversion.injective.mem_set_image).mp hac
  exact hne.ne (ha.2.2 y hy hy')

theorem origin_three : AtLeast 3 (Nest model.field 0) := by
  obtain ⟨A,x,hx,ha⟩ := first
  obtain ⟨B,y,hy,hb⟩ := second
  obtain ⟨C,z,hz,hc⟩ := third
  have hx' : x < 0 := by linarith [hx.2]
  have hxy : y < x := by linarith [hy.2,hx.1]
  have hyz : z < y := by linarith [hz.2,hy.1]
  have hy' := hxy.trans hx'
  have hz' := hyz.trans hy'
  have hab := distinct ha hb hy' hxy
  have hac := distinct ha hc hz' (hyz.trans hxy)
  have hbc := distinct hb hc hz' hyz
  refine ⟨![inversion '' A,inversion '' B,inversion '' C],?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [hab,hab.symm,hac,hac.symm,hbc,hbc.symm] at hij ⊢
  intro i
  fin_cases i
  · exact near_nest ha (hz.1.trans (hyz.trans hxy)) hx'
  · exact near_nest hb (hz.1.trans hyz) hy'
  · exact near_nest hc hz.1 hz'

end Charts.Chen
end PositiveCycles
