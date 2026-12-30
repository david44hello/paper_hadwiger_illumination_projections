-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

def cutAxes (A : Forms r) (J : Finset (Fin r)) (x : Eucl r) :=
  ∀ j ∈ J, A x j = 0

def openCells (A : Forms r) (C : Set (Eucl r)) (U J : Finset (Fin r)) :=
  U.powerset.filter fun s => ∃ x ∈ C, cutAxes A J x ∧
    ∀ j ∈ U, if j ∈ s then 0 < A x j else A x j < 0

def sectionsMet (A : Forms r) (C : Set (Eucl r)) (U J : Finset (Fin r)) :=
  U.powerset.filter fun s => ∃ x ∈ C, cutAxes A (J ∪ s) x

def sideCells (A : Forms r) (C : Set (Eucl r)) (U J : Finset (Fin r)) (i : Fin r) (b : Bool) :=
  U.powerset.filter fun s => ∃ x ∈ C, cutAxes A J x ∧
    (∀ j ∈ U, if j ∈ s then 0 < A x j else A x j < 0) ∧
    if b then 0 < A x i else A x i < 0

end Projection
