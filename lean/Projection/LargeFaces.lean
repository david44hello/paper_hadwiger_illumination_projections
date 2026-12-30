-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Setup
public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r : ℕ}

def LitAt (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    (K : Set (Euc (n+r))) (x : Euc n) (D : Finset (Euc r)) :=
  (∀ d ∈ D, ‖d‖ = 1) ∧ D.card ≤ 2^r ∧
  ∀ z ∈ fiber P K x, ∃ d ∈ D, RelIlluminates (fiber P K x) (ι d) z

end Projection
