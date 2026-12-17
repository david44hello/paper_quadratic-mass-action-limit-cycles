/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Compatible

/-! # Returning a compatible perturbation to the original coordinates -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Weighted

variable {f : Field} {a b h c : ℝ} {p q : Point} {m : Line}

theorem opposite_approx {d : Field} (h : ∀ t, Approximable (pencil f d t) p q) (t : ℝ) :
    Approximable (pencil f (opposite d) t) p q := by
  have he := opposite_pencil f d (-t)
  rw [neg_neg] at he
  rw [he]
  exact h _

def Choice.reverse (d : Choice f p q) : Choice f q p where
  I := d.I.reverse
  H := opposite d.H
  M := d.M
  pos := d.pos
  eval z := by
    rw [opposite_eval,d.eval,Isocline.perturbation,Line.multiple_eval,
      Isocline.perturbation,Line.multiple_eval]
    simp [Isocline.reverse]
  approx t := (opposite_approx d.approx t).symm

theorem pencil_exchange (f g : Field) (t : ℝ) :
    (pencil f g t).exchange = pencil f.exchange g.exchange t := rfl

def Choice.exchange (d : Choice f p q) : Choice f.exchange p.swap q.swap where
  I := d.I.exchange
  H := opposite d.H.exchange
  M z := d.M z.swap
  pos _ hz := d.pos _ ⟨hz.2,hz.1⟩
  eval z := by
    rw [opposite_eval, Field.exchange_eval,d.eval,Isocline.perturbation,Line.multiple_eval,
      Isocline.perturbation,Line.multiple_eval]
    ext <;> simp [Isocline.exchange]
  approx t := by
    apply opposite_approx
    intro s
    rw [← pencil_exchange]
    exact (d.approx s).exchange

theorem choose (hp : Positive p) (hq : Positive q) (hf : Faces f) (hne : p ≠ q)
    (ep : Equilibrium f p) (eq : Equilibrium f q) (dp : 0 < f.det p) (dq : 0 < f.det q) :
    Nonempty (Choice f p q) := by
  have hf' : Faces f.exchange :=
    ⟨fun t ht => by simpa [Field.exchange] using hf.2 t ht,
     fun t ht => by simpa [Field.exchange] using hf.1 t ht⟩
  have hp' : Positive p.swap := ⟨hp.2,hp.1⟩
  have hq' : Positive q.swap := ⟨hq.2,hq.1⟩
  have ep' := (equilibrium_exchange f p.swap).mpr ep
  have eq' := (equilibrium_exchange f q.swap).mpr eq
  have dp' : 0 < f.exchange.det p.swap := by rwa [Field.exchange_det,Prod.swap_swap]
  have dq' : 0 < f.exchange.det q.swap := by rwa [Field.exchange_det,Prod.swap_swap]
  rcases coord_order hp hq hne with h | h | h | h
  · exact ordered hp hq hf h.1 h.2 ep eq dp dq
  · obtain ⟨D⟩ := ordered hq hp hf h.1 h.2 eq ep dq dp
    exact ⟨D.reverse⟩
  · obtain ⟨D⟩ := ordered hp' hq' hf' h.1 h.2 ep' eq' dp' dq'
    exact ⟨D.exchange⟩
  · obtain ⟨D⟩ := ordered hq' hp' hf' h.1 h.2 eq' ep' dq' dp'
    exact ⟨D.reverse.exchange⟩

end Weighted
end PositiveCycles
