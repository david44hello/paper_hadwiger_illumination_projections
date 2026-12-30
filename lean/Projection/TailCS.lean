-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem tail_cs (s t : Sign r) (x : Eucl r) (hs : 0 < phaseWeight s)
    (h : signedSum (coefficient s x) t ≤ phaseWeight s) :
    (∑ i, testVector t i * tailPart s x i) ≤ tailLength s x := by
  by_cases hz : tailLength s x = 0
  · have hnonneg : 0 ≤ ∑ i, tailPart s x i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsum : (∑ i, tailPart s x i ^ 2) = 0 := by
      rw [← Real.sq_sqrt hnonneg]
      change tailLength s x ^ 2 = 0
      rw [hz]
      norm_num
    rw [hz]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i hi
    have hle : tailPart s x i ^ 2 ≤ ∑ j, tailPart s x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (tailPart s x j)) hi
    rw [hsum] at hle
    have hi0 := le_antisymm hle (sq_nonneg (tailPart s x i))
    rw [pow_two, mul_eq_zero, or_self] at hi0
    rw [hi0, mul_zero]
  · have hlen : 0 ≤ tailLength s x := Real.sqrt_nonneg _
    have hid : signedSum (coefficient s x) t * tailLength s x =
        phaseWeight s * (∑ i, testVector t i * tailPart s x i) := by
      unfold signedSum
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      change signFactor (t i) *
          (phaseWeight s * tailPart s x i /
            (tailLength s x * √(i.val+1:ℝ))) * tailLength s x =
        phaseWeight s *
          (signFactor (t i) / √(i.val+1:ℝ) * tailPart s x i)
      have hroot : 0 < √(i.val+1:ℝ) := by positivity
      field_simp <;> ring
    have hmul := mul_le_mul_of_nonneg_right h hlen
    rw [hid] at hmul
    exact le_of_mul_le_mul_left hmul hs

theorem split_cs {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : a+b^2 = 1) : √c * √a + b ≤ √(1+c) := by
  have hid : (√c * √a + b)^2 + (√c * b - √a)^2 = (√(1+c))^2 := by
    calc
      _ = (1 + (√c)^2) * ((√a)^2 + b^2) := by ring
      _ = _ := by
        rw [Real.sq_sqrt hc, Real.sq_sqrt ha, he, mul_one,
          Real.sq_sqrt (by positivity : 0 ≤ 1 + c)]
  have hle : (√c * √a + b)^2 ≤ (√(1+c))^2 := by
    rw [← hid]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hl : 0 ≤ √c * √a + b := by positivity
  exact (sq_le_sq₀ hl (Real.sqrt_nonneg (1+c))).mp hle

end Projection
