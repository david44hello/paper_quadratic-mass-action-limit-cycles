/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Catalogue
import Mathlib.Tactic.Ring

/-! # The nested sums count precisely the labels on the complete list -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

theorem add_zero (x : Total) : add x zero = x := by simp [add,zero]
theorem zero_add (x : Total) : add zero x = x := by simp [add,zero]
theorem add_assoc (x y z : Total) : add (add x y) z = add x (add y z) := by
  simp [add,Nat.add_assoc]

variable {α β : Type}

theorem sum_append (f : α → Total) (a b : List α) :
    sumList f (a ++ b) = add (sumList f a) (sumList f b) := by
  induction a with
  | nil => simp [sumList,zero_add]
  | cons x a ih => simp only [List.cons_append,sumList,ih,add_assoc]

theorem sum_map (f : β → Total) (g : α → β) (a : List α) :
    sumList f (a.map g) = sumList (fun x => f (g x)) a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.map_cons,sumList,ih]

theorem sum_flat (f : β → Total) (g : α → List β) (a : List α) :
    sumList f (a.flatMap g) = sumList (fun x => sumList f (g x)) a := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.flatMap_cons,sum_append,ih,sumList]

theorem sum_product (f : α × β → Total) (a : List α) (b : List β) :
    sumList f (a ×ˢ b) = sumList (fun x => sumList (fun y => f (x,y)) b) a := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.product_cons,sum_append,sum_map,ih]; rfl

theorem tally_eq : sumList (fun v => score (label v)) catalogue = total := by
  rw [catalogue,sum_flat]
  simp only [sum_map,options,sum_product]
  rfl

def eqLabel (l : Label) (v : Entry) := decide (label v = l)

def bucket (l : Label) (a : List Entry) := a.filter (eqLabel l)

theorem buckets (a : List Entry) :
    sumList (fun v => score (label v)) a =
      ⟨(bucket .flat a).length,(bucket .single a).length,
        (bucket .mixed a).length,(bucket .error a).length⟩ := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [sumList,ih]
    cases h : label x <;>
      simp [bucket,eqLabel,h,score,add,zero,Nat.add_comm]

end Census
end PositiveCycles
