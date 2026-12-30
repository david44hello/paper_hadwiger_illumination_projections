-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

private lemma sum_head_tail (s : Sign r) (x : Eucl r)
    (hz : ∀ i : Fin r, i.val < (changes s).card → x i = 0)
    (f : Fin r → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) :
    (∑ i, f i (x i)) = (∑ i ∈ headSet s, f i (x i)) +
      ∑ i, f i (tailPart s x i) := by
  unfold headSet
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hi : (changes s).card ≤ i.val
  · by_cases hw : (i.val + 1 : ℝ) ≤ phaseWeight s
    · simp [hi, hw, tailPart, not_lt_of_ge hw, hf]
    · simp [hi, hw, tailPart, lt_of_not_ge hw, hf]
  · simp [hi, tailPart, hz i (lt_of_not_ge hi), hf]

theorem head_tail (s t : Sign r) (x : Eucl r) (hx : ‖x‖ = 1)
    (hz : ∀ i : Fin r, i.val < (changes s).card → x i = 0) :
    (∑ i ∈ headSet s, x i ^ 2) + tailLength s x ^ 2 = 1 ∧
    ⟪testVector t,x⟫ = (∑ i ∈ headSet s, testVector t i * x i) +
      ∑ i, testVector t i * tailPart s x i := by
  constructor
  · have hnonneg : 0 ≤ ∑ i, tailPart s x i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [tailLength, Real.sq_sqrt hnonneg]
    calc
      (∑ i ∈ headSet s, x i ^ 2) + ∑ i, tailPart s x i ^ 2
          = ∑ i, x i ^ 2 :=
        (sum_head_tail s x hz (fun _ a => a ^ 2) (by simp)).symm
      _ = ‖x‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      _ = 1 := by simp [hx]
  · calc
      ⟪testVector t,x⟫ = ∑ i, testVector t i * x i := by
        simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
      _ = (∑ i ∈ headSet s, testVector t i * x i) +
          ∑ i, testVector t i * tailPart s x i :=
        sum_head_tail s x hz (fun i a => testVector t i * a) (by simp)

end Projection
