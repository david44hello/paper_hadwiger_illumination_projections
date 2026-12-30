-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Hamming

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {paint : Corner n → Bool}

private lemma card_sdiff_inter_sum (x y : Corner n) :
    (x \ y).card + (x ∩ y).card = x.card := by
  have hd : Disjoint (x \ y) (x ∩ y) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
  have he : (x \ y) ∪ (x ∩ y) = x := by
    ext i
    by_cases hi : i ∈ y <;> simp [hi]
  rw [← Finset.card_union_of_disjoint hd, he]

private lemma differences_eq_union (x y : Corner n) :
    differences x y = (x \ y) ∪ (y \ x) := by
  ext i
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [hx, hy]

theorem even_hamming {x y : Corner n} (h : parity x = parity y) :
    hamming x y % 2 = 0 := by
  have hd : Disjoint (x \ y) (y \ x) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hx := card_sdiff_inter_sum x y
  have hy := card_sdiff_inter_sum y x
  rw [Finset.inter_comm y x] at hy
  unfold hamming
  rw [differences_eq_union, Finset.card_union_of_disjoint hd]
  by_cases hx0 : x.card % 2 = 0 <;>
    by_cases hy0 : y.card % 2 = 0 <;>
    simp [parity, hx0, hy0] at h <;> omega

private lemma mem_differences_iff_sum (x y : Corner n) (i : Fin n) :
    i ∈ differences x y ↔ (bits x + bits y) i = 1 := by
  rw [mem_differences]
  change (¬ (i ∈ x ↔ i ∈ y)) ↔
    (if i ∈ x then (1 : ℝ) else 0) + (if i ∈ y then (1 : ℝ) else 0) = 1
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> norm_num [hx, hy]

theorem hamming_pair {x y t u : Corner n} (h : bits x + bits y = bits t + bits u) :
    differences x y = differences t u := by
  ext i
  rw [mem_differences_iff_sum x y i, mem_differences_iff_sum t u i, h]

end Projection
