-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BlockTotals

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem blockCount_first_two {r : ℕ} (hr : 4 ≤ r) :
    blockCount 0 r = 2 + blockCount 2 (r-2) := by
  have h₀ : nextBlock 0 r = 1 := by simp [nextBlock]
  have h₁ : nextBlock 1 (r-1) = 1 := by simp [nextBlock]
  have s₀ := blockCount_step (h := 0) (d := r) (by omega) (by omega)
  have s₁ := blockCount_step (h := 1) (d := r-1) (by omega) (by omega)
  rw [h₀] at s₀
  rw [h₁, Nat.sub_sub] at s₁
  change blockCount 0 r = 1 + blockCount 1 (r-1) at s₀
  change blockCount 1 (r-1) = 1 + blockCount 2 (r-2) at s₁
  omega

private theorem exponent_le_ceil_logb {n : ℕ} {x : ℝ}
    (h : (4/3:ℝ)^n ≤ x) :
    n ≤ ⌈Real.logb (4/3) x⌉₊ := by
  have hlog := Real.log_le_log (by positivity : 0 < (4/3:ℝ)^n) h
  rw [Real.log_pow] at hlog
  have hb : 0 < Real.log (4/3) :=
    Real.log_pos (by norm_num)
  have hn : (n : ℝ) ≤ Real.logb (4/3) x := by
    unfold Real.logb
    exact (le_div_iff₀ hb).2 hlog
  exact_mod_cast hn.trans (Nat.le_ceil (Real.logb (4/3) x))

theorem block_count_log {r : ℕ} (hr : 4 ≤ r)
    (h : (2:ℝ)*(4/3:ℝ)^(blockCount 2 (r-2)-2) ≤ (2:ℝ)+(↑(r-2) : ℝ)) :
    blockCount 0 r ≤ 4 + ⌈Real.logb (4/3) (r:ℝ)⌉₊ := by
  have hs : (2:ℝ)+(↑(r-2) : ℝ) = (r:ℝ) := by
    rw [Nat.cast_sub (show 2 ≤ r by omega), Nat.cast_ofNat]
    ring
  rw [hs] at h
  have hp : (4/3:ℝ)^(blockCount 2 (r-2)-2) ≤ (r:ℝ) := by
    linarith [show 0 ≤ (r:ℝ) by positivity]
  have hn := exponent_le_ceil_logb hp
  rw [blockCount_first_two hr]
  omega

end Projection
