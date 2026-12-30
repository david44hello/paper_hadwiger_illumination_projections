-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

def InClosedCell (A : Forms r) (s : Sign r) (u : Eucl r) : Prop :=
  ‖u‖ = 1 ∧ ∀ i, if s i then 0 ≤ A u i else A u i ≤ 0

end Projection
