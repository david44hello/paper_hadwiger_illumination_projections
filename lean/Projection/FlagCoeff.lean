-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem coeff_var (s : Sign r) (x : Eucl r) (ha : 0 < phaseWeight s) :
    (∑ i, coefficient s x i ^ 2) ≤ phaseWeight s := by
  by_cases h : tailLength s x = 0
  · simpa [coefficient, h] using ha.le
  have ht : 0 < tailLength s x ^ 2 := sq_pos_of_ne_zero h
  have hsum : tailLength s x ^ 2 = ∑ i, tailPart s x i ^ 2 := by
    unfold tailLength
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  calc
    (∑ i, coefficient s x i ^ 2) ≤
        ∑ i, phaseWeight s * tailPart s x i ^ 2 / tailLength s x ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : phaseWeight s < (i.val + 1 : ℝ)
      · have hp : 0 < (i.val + 1 : ℝ) := lt_trans ha hi
        rw [coefficient, div_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le]
        apply (div_le_div_iff₀ (mul_pos ht hp) ht).2
        calc
          _ = phaseWeight s *
              (phaseWeight s * tailPart s x i ^ 2 * tailLength s x ^ 2) := by
            ring
          _ ≤ (i.val + 1 : ℝ) *
              (phaseWeight s * tailPart s x i ^ 2 * tailLength s x ^ 2) :=
            mul_le_mul_of_nonneg_right hi.le
              (mul_nonneg (mul_nonneg ha.le (sq_nonneg _)) ht.le)
          _ = _ := by ring
      · simp [coefficient, tailPart, hi]
    _ = phaseWeight s := by
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hsum,
        mul_div_assoc, div_self (ne_of_gt ht), mul_one]

end Projection
