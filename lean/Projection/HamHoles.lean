-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Hamming

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {V : Finset (Corner n)} {paint : Corner n → Bool}

theorem two_toggles {x : Corner n} {i j : Fin n} (h : i ≠ j) :
    hamming (toggle x i) (toggle x j) = 2 := by
  have hd : differences (toggle x i) (toggle x j) = {i, j} := by
    apply Finset.ext
    intro k
    rw [mem_differences, Finset.mem_insert, Finset.mem_singleton]
    by_cases hki : k = i
    · subst k
      by_cases hi : i ∈ x <;> simp [toggled_bit, other_bit h x, hi]
    · by_cases hkj : k = j
      · subst k
        by_cases hj : j ∈ x <;> simp [toggled_bit, other_bit h.symm x, hj]
      · simp [other_bit hki x, other_bit hkj x, hki, hkj]
  rw [hamming, hd]
  exact Finset.card_pair h

theorem missing_unique (hs : SeparatedHoles V paint) {x : Corner n} {i j : Fin n}
    (hi : toggle x i ∈ missing V) (hj : toggle x j ∈ missing V) : i = j := by
  by_contra h
  exact (hs _ hi _ hj).1 (two_toggles h)

theorem good_card (hs : SeparatedHoles V paint) (x y : Corner n) :
    hamming x y ≤ (goodIndices V x y).card + 2 := by
  let bad (z : Corner n) : Corner n :=
    Finset.univ.filter fun i => toggle z i ∈ missing V
  have hbad (z : Corner n) : (bad z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact missing_unique hs (x := z) (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2
  have hcover : differences x y ⊆ goodIndices V x y ∪ (bad x ∪ bad y) := by
    intro i hi
    simp only [Finset.mem_union, goodIndices, bad, Finset.mem_filter, missing,
      Finset.mem_sdiff, Finset.mem_univ, hi, true_and]
    tauto
  have hu : (bad x ∪ bad y).card ≤ 2 := by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hbad x) (hbad y))
  calc
    hamming x y ≤ (goodIndices V x y ∪ (bad x ∪ bad y)).card :=
      Finset.card_le_card hcover
    _ ≤ (goodIndices V x y).card + (bad x ∪ bad y).card :=
      Finset.card_union_le _ _
    _ ≤ (goodIndices V x y).card + 2 := Nat.add_le_add le_rfl hu

end Projection
