-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BlockTotals
public import Projection.BlockSize

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem block_totals_bound {h d : ℕ} (hv : ValidStage h d) :
    0 < blockTotal h d ∧ blockTotal h d ≤ (d:ℝ) ∧
    blockTotal h d ≤ 4 * (blockCount h d:ℝ) := by
  induction d using Nat.strong_induction_on generalizing h with
  | ind d ih =>
    obtain ⟨hd, hr, hg⟩ := hv
    obtain ⟨hk, hkd, hrem, _, htwo, _, _, hnext⟩ := step_size hd hr hg
    obtain ⟨hp, hpk, hp4, _⟩ := price_bounds hk htwo
    have htail :
        0 ≤ blockTotal (h + nextBlock h d) (d - nextBlock h d) ∧
        blockTotal (h + nextBlock h d) (d - nextBlock h d) ≤
          ((d - nextBlock h d : ℕ) : ℝ) ∧
        blockTotal (h + nextBlock h d) (d - nextBlock h d) ≤
          4 * (blockCount (h + nextBlock h d) (d - nextBlock h d) : ℝ) := by
      by_cases hz : d - nextBlock h d = 0
      · simp [hz]
      · have hv' : ValidStage (h + nextBlock h d) (d - nextBlock h d) :=
          ⟨by omega, by omega, hnext⟩
        obtain ⟨ht, htd, htc⟩ :=
          ih (d - nextBlock h d) (by omega) (h := h + nextBlock h d) hv'
        exact ⟨ht.le, htd, htc⟩
    obtain ⟨ht, htd, htc⟩ := htail
    rw [blockTotal_step hk hkd, blockCount_step hk hkd]
    refine ⟨add_pos_of_pos_of_nonneg hp ht, ?_, ?_⟩
    · calc
        _ ≤ (nextBlock h d : ℝ) + ((d - nextBlock h d : ℕ) : ℝ) :=
          add_le_add hpk htd
        _ = (d : ℝ) := by
          rw [Nat.cast_sub hkd]
          ring
    · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact add_le_add hp4 htc

end Projection
