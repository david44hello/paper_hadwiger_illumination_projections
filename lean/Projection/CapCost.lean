-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule
public import Projection.StageOrder
public import Projection.CutBinomial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

theorem budget_choose {s : ℕ} (hs : s < N) (hr : 256 * 2^N ≤ r) :
    2^((N-s+8)*2^s) ≤ Nat.choose r (2^s) := by
  rw [pow_mul]
  refine choose_ratio (2^s) (2^(N-s+8)) r ?_ ?_
  · change 0 < (2 : ℕ)^s
    positivity
  · rw [← pow_add, show s + (N-s+8) = 8 + N by omega, pow_add]
    exact hr

end Projection
