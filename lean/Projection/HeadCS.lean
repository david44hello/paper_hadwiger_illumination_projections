-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

private lemma testVector_apply_sq (s : Sign r) (i : Fin r) :
    testVector s i ^ 2 = (i.val+1:ℝ)⁻¹ := by
  change (signFactor (s i) / √(i.val+1:ℝ)) ^ 2 = _
  have hs : signFactor (s i) ^ 2 = 1 := by
    cases s i <;> norm_num [signFactor]
  rw [div_pow, hs, Real.sq_sqrt (by positivity), one_div]

theorem head_cs (s t : Sign r) (x : Eucl r)
    (hh : (∑ i ∈ headSet s, (i.val+1:ℝ)⁻¹) ≤ 1 + log (splitWidth r)) :
    (∑ i ∈ headSet s, testVector t i * x i) ≤
      √(1 + log (splitWidth r)) * √(∑ i ∈ headSet s, x i ^ 2) := by
  have hsq : (∑ i ∈ headSet s, testVector t i ^ 2) ≤
      1 + log (splitWidth r) := by
    simp only [testVector_apply_sq]
    exact hh
  calc
    _ ≤ √(∑ i ∈ headSet s, testVector t i ^ 2) *
        √(∑ i ∈ headSet s, x i ^ 2) := by
      exact Real.sum_mul_le_sqrt_mul_sqrt (headSet s)
        (fun i => testVector t i) (fun i => x i)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq)
      (Real.sqrt_nonneg _)

theorem harmonic_norm (s : Sign r) : ‖testVector s‖ ^ 2 = harmonicMass r := by
  rw [EuclideanSpace.norm_sq_eq, harmonicMass]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs, testVector_apply_sq]

end Projection
