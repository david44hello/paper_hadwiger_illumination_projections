-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.PrimalDual
public import Projection.ValueBounds

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

def weightMeasure (w : ℝ → ℝ) :=
  (volume.restrict (Icc 0 1)).withDensity (fun x => ENNReal.ofReal (w x))

def excess (μ ν : Measure ℝ) (p t : ℝ) :=
  μ.real (Icc t 1) - p * ν.real (Icc t 1)

/-- A continuous test on a suffix. The unrestricted case has a=0. -/
def TailTest (a l T : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc a 1) ∧ MapsTo z (Icc a 1) (Ico 0 1) ∧
  AntitoneOn z (Icc a 1) ∧ (∀ x ∈ Icc a l, z x = z a) ∧
  ∀ x ∈ Icc T 1, z x = z T

def CutSet (q T : ℝ) := insert (0:ℝ) (Icc q T)

end Projection
