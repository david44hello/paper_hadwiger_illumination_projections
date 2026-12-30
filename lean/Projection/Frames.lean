-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Orthant
public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

/-- A set of signed unit rays with a specified support bound. -/
def FrameSet {r : ℕ} (D : Finset (Eucl r)) (k : ℕ) (γ : ℝ) :=
  D.Nonempty ∧ D.card ≤ k ∧ (∀ d ∈ D, ‖d‖ = 1) ∧
  (∀ d ∈ D, -d ∈ D) ∧ Supports (D : Set (Eucl r)) γ

def FrameBound (r k : ℕ) (R : ℝ) :=
  ∀ t < R, ∃ D : Finset (Eucl r), FrameSet D k t

end Projection
