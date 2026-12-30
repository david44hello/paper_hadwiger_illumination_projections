-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem earlier_small {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    {x : Eucl r} (hx : ‖x‖ = 1) {j l : Fin r}
    (hl : l < j)
    (h : |termAt δ x ⟨0,by omega⟩ l| ≤ (r:ℝ) * |termAt δ x ⟨0,by omega⟩ j|) :
    |x l| ≤ (r:ℝ) * δ := by
  have hj : |x j| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← hx]
    first
    | exact PiLp.norm_apply_le x j
    | rw [EuclideanSpace.norm_eq]
      exact Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have hp : δ ^ j.val ≤ δ ^ l.val * δ := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hd.le hd'.le
      (show l.val + 1 ≤ j.val from hl)
  change |(δ ^ 1) ^ l.val * x l| ≤
    (r : ℝ) * |(δ ^ 1) ^ j.val * x j| at h
  simp only [pow_one, abs_mul, abs_pow, abs_of_pos hd] at h
  apply le_of_mul_le_mul_left _ (pow_pos hd l.val)
  calc
    δ ^ l.val * |x l| ≤ (r : ℝ) * (δ ^ j.val * |x j|) := h
    _ ≤ (r : ℝ) * (δ ^ l.val * δ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
      exact (mul_le_of_le_one_right (pow_pos hd j.val).le hj).trans hp
    _ = δ ^ l.val * ((r : ℝ) * δ) := mul_left_comm _ _ _

end Projection
