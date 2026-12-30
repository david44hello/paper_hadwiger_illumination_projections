-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Neighbors

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ}

def Affected (V : Finset (Corner n)) (x : Corner n) : Prop :=
  ∃ i, toggle x i ∈ missing V

def Removed (V : Finset (Corner n)) (paint : Corner n → Bool) (p : Bool) (x : Corner n) : Prop :=
  ∃ i, toggle x i ∈ missing V ∧ paint (toggle x i) = p

def goodIndices (V : Finset (Corner n)) (x y : Corner n) : Corner n :=
  (differences x y).filter fun i => toggle x i ∈ V ∧ toggle y i ∈ V

@[simp] theorem mem_differences (x y : Corner n) (i) :
    i ∈ differences x y ↔ ¬ (i ∈ x ↔ i ∈ y) := by simp [differences]

@[simp] theorem toggle_twice (x : Corner n) (i) :
    toggle (toggle x i) i = x := by
  ext j
  by_cases h : j = i
  · subst j
    simp [toggled_bit] <;> tauto
  · simp [other_bit h]

theorem hamming_toggle (x y : Corner n) (i) :
    hamming (toggle x i) (toggle y i) = hamming x y := by
  unfold hamming
  congr 1
  ext j
  by_cases h : j = i
  · subst j
    simp [toggled_bit] <;> tauto
  · simp [other_bit h]

end Projection
