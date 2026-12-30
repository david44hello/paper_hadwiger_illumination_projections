-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.SplitLayers
public import Projection.RawCard
public import Projection.LayerSum

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

/-- Logarithmic number of layers that can be handled in each window. -/
def windowLength (N s : ℕ) := Nat.log 2 (N-s) - 16

/-- One quarter of a lower bound on the binary logarithm of the available cells. -/
def stageBudget (N s : ℕ) := ((N-s+8)*2^s)/4

def stageOverhead (N : ℕ) := (2*N^3+1)^(Nat.log 2 N) + 768

def windowFactor (k : ℕ) : ℝ := (1-((k:ℝ)⁻¹)^2/2)^2

def windowCharge (N s : ℕ) : ℝ :=
  if 19 ≤ windowLength N s then ((windowLength N s:ℝ) - 18)⁻¹ else 0

def coveredLayer (N t : ℕ) :=
  Nat.log 2 N ≤ t ∧ 19 ≤ windowLength N t

def windowFee (N : ℕ) : ℝ :=
  ∑ s ∈ Finset.range N, windowCharge N s

def DotBound (y : Eucl r) (U : Finset (Eucl r)) (H : ℝ) :=
  ∀ x ∈ U, ⟪y,x⟫ ≤ H

def WindowControl (V : ℕ → Submodule ℝ (Eucl r))
    (s q k : ℕ) (U : Finset (Eucl r)) :=
  ∀ (y : Eucl r) (H : ℝ), 0 ≤ H → DotBound y U H →
    windowFactor k * (∑ i ∈ Finset.range q,
      windowWeight q i * ‖(V (s+i)).starProjection y‖^2) ≤ H^2

def CoarseControl (V : Submodule ℝ (Eucl r)) (U : Finset (Eucl r)) :=
  ∀ (y : Eucl r) (H : ℝ), 0 ≤ H → DotBound y U H →
    ‖V.starProjection y‖^2 ≤ 12288 * H^2

theorem netScale_pos (q i : ℕ) : 1 ≤ netScale q i := by
  unfold netScale
  exact Nat.succ_le_of_lt (by positivity)

theorem windowFactor_bounds {k : ℕ} (hk : 1 ≤ k) : windowFactor k ∈ Icc 0 1 := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hi : (k:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hs : ((k:ℝ)⁻¹)^2 ≤ 1 := pow_le_one₀ (by positivity) hi
  exact ⟨sq_nonneg _, pow_le_one₀ (by linarith) (by linarith [sq_nonneg (k:ℝ)⁻¹])⟩

end Projection
