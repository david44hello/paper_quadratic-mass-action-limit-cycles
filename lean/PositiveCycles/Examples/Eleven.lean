/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Certificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Eleven arrows, four simple equilibria and the time-reversing symmetry -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def offset : ℝ := (2+μ)/(8+2*μ)
def saddle : Point := (1+offset,2+2*offset)

theorem eleven_steps : DistinctSteps eleven := by
  norm_num [DistinctSteps,eleven]

theorem eleven_ok : Admissible eleven ∧ SmallProducts eleven := by
  norm_num [Admissible,SmallProducts,eleven,μ]

theorem eleven_rational : RationalRates eleven := by
  let m : ℚ := 1/10^12
  have hm : μ = m := by norm_num [μ,m]
  intro a ha
  simp only [eleven,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,by norm_num⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨4,by norm_num⟩
  · exact ⟨4,by norm_num⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨10+3*m,by push_cast; simp [hm]⟩
  · exact ⟨2+m,by push_cast; simp [hm]⟩
  · exact ⟨10+3*m,by push_cast; simp [hm]⟩
  · exact ⟨16-2*m,by push_cast; simp [hm]⟩
  · exact ⟨20-2*m,by push_cast; simp [hm]⟩
  · exact ⟨8,by norm_num⟩

theorem eleven_field : massAction eleven = baseField := by
  norm_num [massAction,collect,coeff,eleven,Reaction.dx,Reaction.dy,baseField]

theorem reflect_twice (z : Point) : reflect (reflect z) = z := by simp [reflect]

theorem symmetric (z : Point) : baseField.eval (reflect z) = baseField.eval z := by
  apply Prod.ext <;> simp only [baseField,reflect,Field.eval,Quad.eval] <;> ring

theorem local_field (u v : ℝ) :
    baseField.eval (fromLocal (u,v)) = (du u v,2*du u v-dv u v) := by
  apply Prod.ext <;> simp only [baseField,fromLocal,Field.eval,Quad.eval,du,dv] <;> ring

theorem local_left (z : Point) : fromLocal (toLocal z) = z := by
  apply Prod.ext <;> simp [fromLocal,toLocal]
  ring

theorem local_right (w : Point) : toLocal (fromLocal w) = w := by
  apply Prod.ext <;> simp [fromLocal,toLocal]
  ring

theorem factorization (x y : ℝ) :
    let t := x-1
    let w := y-x-1
    baseField.P.eval (x,y) = (t-w)*(t-w-1) ∧
    baseField.Q.eval (x,y) - 4 * baseField.P.eval (x,y) = w*((2+μ)*(2*t-1)+4*w) := by
  dsimp only [baseField,Quad.eval]
  constructor <;> ring

theorem fixed_points : Equilibrium baseField p ∧ Equilibrium baseField q ∧ p ≠ q := by
  norm_num [Equilibrium,p,q,baseField,Field.eval,Quad.eval,μ,Prod.mk.injEq,Prod.mk_eq_zero]

theorem fixed_det : baseField.det p = 2+μ ∧ baseField.det q = 2+μ := by
  norm_num [Field.det,Quad.dx,Quad.dy,baseField,p,q,μ]

theorem fixed_trace : baseField.trace p = -μ ∧ baseField.trace q = μ := by
  norm_num [Field.trace,Quad.dx,Quad.dy,baseField,p,q,μ]

theorem saddles :
    Equilibrium baseField saddle ∧ Equilibrium baseField (reflect saddle) ∧
    baseField.det saddle = -(2+μ) ∧ baseField.det (reflect saddle) = -(2+μ) := by
  norm_num [Equilibrium,saddle,reflect,offset,baseField,Field.eval,Quad.eval,Field.det,
    Quad.dx,Quad.dy,μ,Prod.mk_eq_zero]

theorem equilibria (z : Point) :
    Equilibrium baseField z ↔ z = p ∨ z = q ∨ z = saddle ∨ z = reflect saddle := by
  constructor
  · obtain ⟨x,y⟩ := z
    intro h
    have hp : baseField.P.eval (x,y) = 0 := congrArg Prod.fst h
    have hq : baseField.Q.eval (x,y) = 0 := congrArg Prod.snd h
    obtain ⟨hp',hq'⟩ := factorization x y
    rw [hp] at hp'
    rw [hp,hq,mul_zero,sub_zero] at hq'
    rcases mul_eq_zero.mp hp'.symm with h1|h1 <;>
      rcases mul_eq_zero.mp hq'.symm with h2|h2
    · left
      apply Prod.ext <;> simp only [p] <;> linarith
    · right; right; left
      apply Prod.ext <;> simp only [saddle,offset] <;> unfold μ at * <;> linarith
    · right; left
      apply Prod.ext <;> simp only [q] <;> linarith
    · right; right; right
      apply Prod.ext <;> simp only [reflect,saddle,offset] <;> unfold μ at * <;> linarith
  · rintro (rfl|rfl|rfl|rfl)
    · exact fixed_points.1
    · exact fixed_points.2.1
    · exact saddles.1
    · exact saddles.2.1

theorem four_simple : FourSimple baseField := by
  classical
  constructor
  · refine ⟨{p,q,saddle,reflect saddle},?_,fun z => ?_⟩
    · norm_num [p,q,reflect,saddle,offset,μ]
    · simp only [Finset.mem_insert,Finset.mem_singleton,equilibria]
  · intro z hz
    rcases (equilibria z).mp hz with rfl|rfl|rfl|rfl
    · rw [fixed_det.1]; norm_num [μ]
    · rw [fixed_det.2]; norm_num [μ]
    · rw [saddles.2.2.1]; norm_num [μ]
    · rw [saddles.2.2.2]; norm_num [μ]

theorem eleven_exact : ExactEleven :=
  ⟨rfl,eleven_steps,eleven_ok.1,eleven_ok.2,eleven_rational,eleven_field,
    four_simple,fixed_points,fixed_det,fixed_trace,symmetric,local_field⟩

end PositiveCycles.Examples
