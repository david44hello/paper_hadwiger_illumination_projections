-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BlockSize
public import Projection.BlockTotals

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem blockCount_two {h : ℕ} (hh : 2 ≤ h) :
    blockCount h 2 = 1 := by
  have hk : nextBlock h 2 = 2 := by
    unfold nextBlock
    rw [if_neg (by omega), if_pos rfl]
  rw [blockCount_step (h := h) (d := 2) (by omega) (by omega), hk]
  simp

theorem block_growth {h d : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d) :
    (h:ℝ) * (4/3:ℝ)^(blockCount h d - 2) ≤ (h:ℝ) + d := by
  induction d using Nat.strong_induction_on generalizing h with
  | ind d ih =>
    obtain ⟨hk, hkd, hgap, _, _, _, hgrow, _⟩ :=
      step_size (h := h) hd (by omega) (Or.inl (by omega))
    rw [blockCount_step hk hkd]
    generalize hkdef : nextBlock h d = k at hk hkd hgap hgrow ⊢
    by_cases hc : blockCount (h+k) (d-k) < 2
    · have he : 1 + blockCount (h+k) (d-k) - 2 = 0 := by omega
      rw [he, pow_zero, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    have hrem : 3 ≤ d-k := by
      by_contra hsmall
      have hcases : d-k = 0 ∨ d-k = 2 := by omega
      rcases hcases with hz | ht
      · rw [hz, blockCount_zero] at hc
        omega
      · rw [ht, blockCount_two (h := h+k) (by omega)] at hc
        omega
    have hg : h ≤ 3*k := hgrow hh hrem
    have hg' : (h : ℝ) * (4/3 : ℝ) ≤ ((h+k : ℕ) : ℝ) := by
      have hcast : (h : ℝ) ≤ 3 * (k : ℝ) := by
        exact_mod_cast hg
      rw [Nat.cast_add]
      linarith only [hcast]
    have hrec := ih (d-k) (by omega) (h := h+k) (by omega) (by omega)
    have he : 1 + blockCount (h+k) (d-k) - 2 =
        (blockCount (h+k) (d-k) - 2) + 1 := by omega
    calc
      (h : ℝ) * (4/3 : ℝ)^(1 + blockCount (h+k) (d-k) - 2) =
          ((h : ℝ) * (4/3 : ℝ)) *
            (4/3 : ℝ)^(blockCount (h+k) (d-k) - 2) := by
              rw [he, pow_succ]
              ring
      _ ≤ ((h+k : ℕ) : ℝ) *
            (4/3 : ℝ)^(blockCount (h+k) (d-k) - 2) :=
          mul_le_mul_of_nonneg_right hg' (by positivity)
      _ ≤ ((h+k : ℕ) : ℝ) + ((d-k : ℕ) : ℝ) := hrec
      _ = (h : ℝ) + d := by
          rw [Nat.cast_add, Nat.cast_sub hkd]
          ring

end Projection
