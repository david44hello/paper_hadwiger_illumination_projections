-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Blocks

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

def blockCount (h d : ℕ) : ℕ :=
  let k := nextBlock h d
  if 0 < k ∧ k ≤ d then 1 + blockCount (h+k) (d-k) else 0
termination_by d
decreasing_by omega

def ValidStage (h d : ℕ) : Prop :=
  2 ≤ d ∧ 4 ≤ h+d ∧ (h ≠ 1 ∨ 3 ≤ d)

def pairBudget (h : ℕ) : ℕ := if h = 0 then 0 else 2^(h-1)

theorem blockTotal_step {h d : ℕ} (h₁ : 0 < nextBlock h d) (h₂ : nextBlock h d ≤ d) :
    blockTotal h d = blockPrice h (nextBlock h d) +
      blockTotal (h+nextBlock h d) (d-nextBlock h d) := by
  rw [blockTotal]
  simp only [h₁,h₂,and_self,ite_true]

theorem blockCount_step {h d : ℕ} (h₁ : 0 < nextBlock h d) (h₂ : nextBlock h d ≤ d) :
    blockCount h d = 1 + blockCount (h+nextBlock h d) (d-nextBlock h d) := by
  rw [blockCount]
  simp only [h₁,h₂,and_self,ite_true]

@[simp] theorem blockTotal_zero (h : ℕ) : blockTotal h 0 = 0 := by
  rw [blockTotal]
  dsimp only
  split <;> first | rfl | omega

@[simp] theorem blockCount_zero (h : ℕ) : blockCount h 0 = 0 := by
  rw [blockCount]
  dsimp only
  split <;> first | rfl | omega

end Projection
