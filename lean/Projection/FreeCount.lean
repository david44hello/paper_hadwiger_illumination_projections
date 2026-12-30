-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Frames

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {r n h k : ℕ}

theorem half_count {r : ℕ} (hr : 32 ≤ r) :
    2*3^(r/2) + 2*3^(r-r/2) ≤ 2^(r-1) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h : r ≤ 33
    · interval_cases r <;> norm_num
    have hprev := ih (r - 2) (by omega) (by omega)
    have h₁ : r / 2 = (r - 2) / 2 + 1 := by omega
    have h₂ : r - r / 2 = (r - 2 - (r - 2) / 2) + 1 := by omega
    have h₃ : r - 1 = (r - 2 - 1) + 2 := by omega
    rw [h₂, h₁, h₃, pow_succ, pow_succ,
      pow_add (2 : ℕ) (r - 2 - 1) 2, show (2 : ℕ) ^ 2 = 4 by rfl]
    omega

end Projection
