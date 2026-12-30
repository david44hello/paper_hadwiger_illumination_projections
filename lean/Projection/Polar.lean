-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Orthant

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

abbrev Tri := Eucl 3
abbrev Oct := Sign 3

def north : Oct := fun _ => true
def south : Oct := fun _ => false

/-- A family of sheared coordinate functionals converging to the first projection. -/
def row3 (ε : ℝ) (u : Tri) (i : Fin 3) : ℝ :=
  ![u 0, u 0 + ε * u 1, u 0 + ε * u 2] i

def limiting (v : Oct → Tri) : Prop :=
  (∀ s, ‖v s‖ = 1) ∧ 0 ≤ v north 0 ∧ v south 0 ≤ 0 ∧
    (∀ s, s ≠ north → s ≠ south → v s 0 = 0)

def test3 (t a : ℝ) : Tri :=
  WithLp.toLp 2 ![t, cos a, sin a]

def horizontal (x : Tri) (a : ℝ) := x 1 * cos a + x 2 * sin a

def support3 (v : Oct → Tri) : Prop :=
  ∀ t a : ℝ, ∃ s, Real.sqrt (3/7) * Real.sqrt (t^2+1) <
    t * v s 0 + horizontal (v s) a

end Projection
