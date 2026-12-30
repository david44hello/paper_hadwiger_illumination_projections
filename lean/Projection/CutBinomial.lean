-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.FindSlice
public import Projection.BlockPlacement

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma choose_ratio_identity (r h : ℕ) :
    (r + 1) * Nat.choose r h = (h + 1) * Nat.choose (r + 1) (h + 1) := by
  induction r generalizing h with
  | zero =>
    cases h with
    | zero => simp
    | succ h => simp [Nat.choose]
  | succ r ih =>
    cases h with
    | zero => simp
    | succ h =>
      calc
        (r + 1 + 1) * Nat.choose (r + 1) (h + 1) =
            (r + 1) * (Nat.choose r h + Nat.choose r (h + 1)) +
              Nat.choose (r + 1) (h + 1) := by
          rw [← Nat.choose_succ_succ r h]
          ring
        _ = (h + 1) * Nat.choose (r + 1) (h + 1) +
              (h + 1 + 1) * Nat.choose (r + 1) (h + 1 + 1) +
              Nat.choose (r + 1) (h + 1) := by
          rw [Nat.mul_add, ih h, ih (h + 1)]
        _ = (h + 1 + 1) * Nat.choose (r + 1 + 1) (h + 1 + 1) := by
          rw [Nat.choose_succ_succ (r + 1) (h + 1)]
          ring

theorem choose_ratio (h n r : ℕ) (hh : 1 ≤ h) (hr : h * n ≤ r) :
    n^h ≤ Nat.choose r h := by
  clear hh
  induction h generalizing r with
  | zero => simp
  | succ h ih =>
    by_cases hn : n = 0
    · simp [hn]
    cases r with
    | zero =>
      rw [Nat.succ_mul] at hr
      omega
    | succ r =>
      have hle : h * n ≤ r := by
        rw [Nat.succ_mul] at hr
        omega
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos h)
      calc
        (h + 1) * n ^ (h + 1) = ((h + 1) * n) * n ^ h := by
          rw [pow_succ]
          ring
        _ ≤ (r + 1) * Nat.choose r h :=
          Nat.mul_le_mul hr (ih r hle)
        _ = (h + 1) * Nat.choose (r + 1) (h + 1) :=
          choose_ratio_identity r h

end Projection
