/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Splitting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Constant rotation and realization of an occupied pair after approximation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

def spin (f : Field) : Field := ⟨f.Q.negate, f.P⟩

def spinFor (f : Field) (s : Bool) := if s then spin f else opposite (spin f)

def turn (s : Bool) (t : ℝ) (f : Field) := pencil f (spinFor f s) t

theorem spin_eval (f : Field) (z : Point) :
    (spin f).eval z = (-(f.eval z).2, (f.eval z).1) := by
  simp [spin, Field.eval, Quad.negate, Quad.eval]
  ring

theorem spin_pencil_zero (f : Field) (z : Point) (t : ℝ) :
    Equilibrium (pencil f (spin f) t) z ↔ Equilibrium f z := by
  rw [Equilibrium, eval_pencil, spin_eval, Equilibrium]
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨ha, hb⟩
    have hx : (1+t^2) * (f.eval z).1 = 0 := by linear_combination ha + t * hb
    have h₁ := (mul_eq_zero.mp hx).resolve_left (by positivity)
    exact ⟨h₁, by simpa [h₁] using hb⟩
  · rintro ⟨ha, hb⟩
    simp [ha, hb]

theorem turn_zero (s : Bool) (t : ℝ) (f : Field) (z : Point) :
    Equilibrium (turn s t f) z ↔ Equilibrium f z := by
  cases s
  · change Equilibrium (pencil f (opposite (spin f)) t) z ↔ _
    rw [show pencil f (opposite (spin f)) t = pencil f (spin f) (-t) by
      simpa only [neg_neg] using opposite_pencil f (spin f) (-t)]
    exact spin_pencil_zero _ _ _
  · exact spin_pencil_zero f z t

theorem turn_four (s : Bool) (t : ℝ) {f : Field} (h : FourReal f) :
    FourReal (turn s t f) := by
  obtain ⟨E, hE, he⟩ := h
  exact ⟨E, hE, fun z => (turn_zero _ _ _ _).trans (he z)⟩

theorem continuous_spin_pencil (t : ℝ) : Continuous (fun f => pencil f (spin f) t) := by
  have he (p q : Quad) (i : Fin 6) : (p.pencil q t).coeffs i = p.coeffs i + t*q.coeffs i := by
    fin_cases i <;> rfl
  have hn (q : Quad) (i : Fin 6) : q.negate.coeffs i = -q.coeffs i := by
    fin_cases i <;> rfl
  have hp (i : Fin 6) : Continuous (fun f : Field => f.P.coeffs i) :=
    (continuous_apply i).comp coeffs_continuous.fst
  have hq (i : Fin 6) : Continuous (fun f : Field => f.Q.coeffs i) :=
    (continuous_apply i).comp coeffs_continuous.snd
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    change Continuous (fun f : Field => (f.P.pencil f.Q.negate t).coeffs i)
    simp_rw [he, hn]
    exact (hp i).add (continuous_const.mul (hq i).neg)
  · apply continuous_pi
    intro i
    change Continuous (fun f : Field => (f.Q.pencil f.P t).coeffs i)
    simp_rw [he]
    exact (hq i).add (continuous_const.mul (hp i))

theorem continuous_turn (s : Bool) (t : ℝ) : Continuous (turn s t) := by
  cases s
  · have he : turn false t = fun f => pencil f (spin f) (-t) := by
      funext f
      change pencil f (opposite (spin f)) t = pencil f (spin f) (-t)
      simpa only [neg_neg] using opposite_pencil f (spin f) (-t)
    rw [he]
    exact continuous_spin_pencil _
  · exact continuous_spin_pencil _

variable {f : Field} {p q : Point} {C : Orbit}

theorem spin_rotates (hc : LimitCycle f C) : Rotates f (spin f) C := by
  have hp (z) (hz : z ∈ C) : 0 < cross (f.eval z) ((spin f).eval z) := by
    rw [spin_eval, cross]
    have hn := hc.1.regular hz
    change 0 < (f.eval z).1 * (f.eval z).1 - (f.eval z).2 * -(f.eval z).2
    by_cases h : (f.eval z).1 = 0
    · have h₂ : (f.eval z).2 ≠ 0 := fun hh => hn (Prod.ext h hh)
      nlinarith [sq_pos_of_ne_zero h₂]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (f.eval z).2]
  obtain ⟨z, hz⟩ := hc.1.nonempty
  exact ⟨fun w hw => (hp w hw).le, z, hz, hp z hz⟩

theorem spin_pushes (hc : LimitCycle f C) (s : Bool) : Pushes f (spinFor f s) C s := by
  cases s <;> simpa [Pushes, spinFor] using spin_rotates hc

theorem Approximable.forbid_pair (h : Approximable f p q) (z : QuadraticTheory)
    (hne : p ≠ q) (G : Field → Field) (hc : Continuous G)
    (he : ∀ g x, Equilibrium g x → Equilibrium (G g) x)
    (h4 : ∀ g, FourReal g → FourReal (G g))
    (hp : PairPersists (G f) p)
    (hq : ∀ᶠ g in 𝓝 (G f), Equilibrium g q → Occupied g q) : False := by
  have hh := (hc.continuousAt (x := f)).eventually (hp.and hq)
  obtain ⟨g, ⟨hg, hgp, hgq⟩, h₁, h₂⟩ := ((mem_closure_iff_frequently.mp h).and_eventually hh).exists
  have hn := h₁ (he _ _ hgp)
  obtain ⟨C, hC, -⟩ := Set.not_subsingleton_iff.mp hn
  exact hn (z.four (G g) p q (h4 _ hg.1) hne ⟨C, hC⟩ (h₂ (he _ _ hgq)))

end PositiveCycles
