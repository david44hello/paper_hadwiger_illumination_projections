-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BackwardFacts
public import Projection.Envelope

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- Order interval of decreasing thresholds, with a cutoff near the singular end. -/
def Barrier (T : ℝ) (M v : ℝ → ℝ) : Prop :=
  AntitoneOn v (Ioc 0 T) ∧ ∀ t ∈ Ioc 0 T, 0 ≤ v t ∧ v t ≤ M t

def joinWeight (T C : ℝ) (R v : ℝ → ℝ) (x : ℝ) :=
  if x < T then R x * v x else C

def suffixRoot (W : ℝ → ℝ) (t : ℝ) :=
  sInf {u : ℝ | 0 < u ∧ surplus W t u = 1}

def wall (c : ℝ) (t : ℝ) := 1 + 1 / (2 * (binEntropy t + c))

end Projection
