-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Frames
public import Projection.Flag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r k : ℕ}
theorem axis_frame (hr : 0 < r) : FrameBound r (2*r) (√(r:ℝ))⁻¹ := by
  intro t ht
  let e : OrthonormalBasis (Fin r) ℝ (Eucl r) :=
    EuclideanSpace.basisFun (Fin r) ℝ
  let P := Finset.univ.image (fun i : Fin r => e i)
  let N := Finset.univ.image (fun i : Fin r => -e i)
  let D := P ∪ N
  have memD (d : Eucl r) :
      d ∈ D ↔ (∃ i : Fin r, e i = d) ∨ (∃ i : Fin r, -e i = d) := by
    simp only [D, P, N, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  have hpos (i : Fin r) : e i ∈ D :=
    (memD _).mpr (Or.inl ⟨i, rfl⟩)
  have hneg (i : Fin r) : -e i ∈ D :=
    (memD _).mpr (Or.inr ⟨i, rfl⟩)
  have hP : P.card ≤ r := by
    calc
      P.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
  have hN : N.card ≤ r := by
    calc
      N.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
  refine ⟨D, ⟨e ⟨0, hr⟩, hpos ⟨0, hr⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le P N).trans (Nat.add_le_add hP hN)
  · intro d hd
    rcases (memD d).mp hd with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact e.orthonormal.1 i
    · rw [norm_neg]
      exact e.orthonormal.1 i
  · intro d hd
    rcases (memD d).mp hd with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hneg i
    · rw [neg_neg]
      exact hpos i
  · intro y hy
    obtain ⟨i, hi⟩ := large_axis hr e y hy
    rcases le_total 0 ⟪y, e i⟫ with h | h
    · rw [abs_of_nonneg h] at hi
      exact ⟨e i, hpos i, ht.le.trans hi⟩
    · rw [abs_of_nonpos h] at hi
      refine ⟨-e i, hneg i, ?_⟩
      rw [inner_neg_right]
      exact ht.le.trans hi

end Projection
