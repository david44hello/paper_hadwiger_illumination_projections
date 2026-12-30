-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n r : ℕ}

def renorm {P : Euc (n+r) →ₗ[ℝ] Euc n} (T : Euc r ≃ₗ[ℝ] LinearMap.ker P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) (d : Euc r) : Euc r :=
  ι.symm (‖T d‖⁻¹ • T d)

end Projection
