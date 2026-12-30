-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sections
public import Projection.Blocks
public import Projection.FrankStep

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

def goodRegion (m y : Eucl r) (δ : ℝ) :=
  {v : Eucl r | ‖v‖ < 1 ∧ ⟪y,m⟫ - δ < ⟪y,v⟫}

def signIndex (s : Finset (Fin r)) : Sign r := fun j => decide (j ∈ s)

def ManyCells (A : Forms r) (m : Eucl r) (δ : ℝ) (B : ℕ) :=
  ∀ y : Eucl r, ‖y‖ = 1 →
    B ≤ (openCells A (goodRegion m y δ) Finset.univ ∅).card

def goodCut (A : Forms r) (u : Eucl r) (h : ℕ)
    (v : Finset (Fin r) → Eucl r) :=
  ∀ s ∈ Finset.powersetCard h (Finset.univ : Finset (Fin r)),
    cutAxes A s (v s) ∧ ‖v s‖ ≤ ‖u‖

def rayHull {r : ℕ} (S : Finset (Sign r × Eucl r)) :=
  convexHull ℝ ((Prod.snd '' (S : Set (Sign r × Eucl r))) ∪
    (fun p => -p.2) '' (S : Set (Sign r × Eucl r)))

def StrictCells (A : Forms r) (S : Finset (Sign r × Eucl r)) :=
  Cells A S ∧ ∀ a ∈ S, InCell A a.1 a.2

end Projection
