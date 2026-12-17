/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Choices

/-! # Adding the census results in blocks of four source positions -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

abbrev Total := Block ℕ

def zero : Total := ⟨0,0,0,0⟩

def add (x y : Total) : Total := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩

def score : Label → Total
  | .flat => ⟨1,0,0,0⟩
  | .single => ⟨0,1,0,0⟩
  | .mixed => ⟨0,0,1,0⟩
  | .error => ⟨0,0,0,1⟩
  | .reject => zero

def sumList {α : Type} (f : α → Total) : List α → Total
  | [] => zero
  | a :: t => add (f a) (sumList f t)

def segment (s : Sites) (a : Complex) :=
  sumList (fun b => sumList (fun c =>
    sumList (fun d => score (judge s ⟨a,b,c,d⟩)) (choices s.d)) (choices s.c)) (choices s.b)

def subtotal (s : Sites) := sumList (segment s) (choices s.a)

def total := sumList subtotal supports

end Census
end PositiveCycles
