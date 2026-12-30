-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BlockTotals
public import Projection.BlockSize

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem nextBlock_regular {h d : ℕ} (hh : 2 ≤ h)
    (hd : h / 2 + 2 ≤ d) :
    nextBlock h d = h / 2 := by
  simp only [nextBlock, if_neg (not_lt.mpr hh),
    if_neg (show d ≠ 2 by omega),
    min_eq_left (show h / 2 ≤ d by omega),
    if_neg (show h / 2 + 1 ≠ d by omega)]

private theorem gain_one {h d : ℕ} (hk : nextBlock h (d+1) = 1)
    (ht : blockTotal (h+1) d < (d : ℝ)) :
    blockTotal h (d+1) < ((d+1 : ℕ) : ℝ) := by
  have hp : blockPrice h 1 ≤ ((1 : ℕ) : ℝ) :=
    (price_bounds (h := h) (k := 1) (by decide) (by omega)).2.1
  rw [blockTotal_step (h := h) (d := d+1) (by omega) (by omega),
    hk, Nat.add_sub_cancel, Nat.cast_add, add_comm (d : ℝ)]
  exact add_lt_add_of_le_of_lt hp ht

private theorem gain_pair {h d : ℕ}
    (hrest : ∀ h d, ValidStage h d → blockTotal h d ≤ (d:ℝ))
    (hh : 3 ≤ h) (hd : d = 0 ∨ 2 ≤ d)
    (hk : nextBlock h (d+2) = 2) :
    blockTotal h (d+2) < ((d+2 : ℕ) : ℝ) := by
  have hp : blockPrice h 2 < ((2 : ℕ) : ℝ) :=
    (price_bounds (h := h) (k := 2) (by decide) (by omega)).2.2.2 rfl hh
  have ht : blockTotal (h+2) d ≤ (d : ℝ) := by
    rcases hd with rfl | hd
    · simp
    · exact hrest (h+2) d ⟨hd, by omega, Or.inl (by omega)⟩
  rw [blockTotal_step (h := h) (d := d+2) (by omega) (by omega),
    hk, Nat.add_sub_cancel, Nat.cast_add, add_comm (d : ℝ)]
  exact add_lt_add_of_lt_of_le hp ht

theorem block_gain {r : ℕ} (hr : 5 ≤ r)
    (hrest : ∀ h d, ValidStage h d → blockTotal h d ≤ (d:ℝ)) :
    blockTotal 0 r < (r:ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n + 5 := ⟨r - 5, by omega⟩
  refine gain_one (h := 0) (d := n+4) (by rfl) ?_
  refine gain_one (h := 1) (d := n+3) (by rfl) ?_
  refine gain_one (h := 2) (d := n+2) ?_ ?_
  · exact nextBlock_regular (h := 2) (d := n+3) (by decide) (by omega)
  cases n with
  | zero =>
    exact gain_pair (h := 3) (d := 0) hrest
      (by decide) (by decide) (by decide)
  | succ m =>
    refine gain_one (h := 3) (d := m+2) ?_ ?_
    · exact nextBlock_regular (h := 3) (d := m+3) (by decide) (by omega)
    cases m with
    | zero =>
      exact gain_pair (h := 4) (d := 0) hrest
        (by decide) (by decide) (by decide)
    | succ k =>
      cases k with
      | zero =>
        refine gain_one (h := 4) (d := 2) (by decide) ?_
        exact gain_pair (h := 5) (d := 0) hrest
          (by decide) (by decide) (by decide)
      | succ j =>
        refine gain_pair (h := 4) (d := j+2) hrest
          (by decide) (by omega) ?_
        exact nextBlock_regular (h := 4) (d := j+4) (by decide) (by omega)

end Projection
