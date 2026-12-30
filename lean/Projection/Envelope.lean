-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Backward

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- Legendre expression for a fixed threshold. It is useful to differentiate
with respect to the lower endpoint while holding the threshold fixed. -/
def integrand (w u : ℝ) := max (log (w/u)) 0 - max (w-u) 0 / u

def freeCost (W : ℝ → ℝ) (t u : ℝ) :=
  u⁻¹ + ∫ x in t..1, integrand (W x) u

def entropyCost (W s : ℝ → ℝ) (t : ℝ) := tailLog W t (s t)

def profileDomain (W : ℝ → ℝ) (a : ℝ) : Prop :=
  ContinuousOn W (Icc a 1) ∧ ∀ x ∈ Icc a 1, 0 < W x

end Projection
