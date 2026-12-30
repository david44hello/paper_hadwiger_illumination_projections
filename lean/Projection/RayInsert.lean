-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sampling

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r h B : ℕ} {A : Forms r} {m : Eucl r} {δ : ℝ}

private lemma ray_opposite_twice (s : Sign r) : opposite (opposite s) = s := by
  funext i
  simp [opposite]

private lemma ray_ne_opposite (hr : 1 ≤ r) (s : Sign r) : s ≠ opposite s := by
  intro heq
  let i : Fin r := ⟨0, by omega⟩
  have hi := congrFun heq i
  cases hs : s i <;> simp [opposite, hs] at hi

private lemma ray_closed_of_strict {s : Sign r} {x : Eucl r}
    (hx : InCell A s x) : InClosedCell A s x := by
  refine ⟨hx.1, ?_⟩
  intro i
  have hi := hx.2 i
  by_cases hs : s i = true
  · rw [if_pos hs] at hi ⊢
    exact hi.le
  · rw [if_neg hs] at hi ⊢
    exact hi.le

theorem insert_ray (hr : 1 ≤ r) {S : Finset (Sign r × Eucl r)} (hS : StrictCells A S)
    {s : Sign r} {v : Eucl r} (hpos : 0 < ‖v‖) (hv : ‖v‖ < 1)
    (hcell : InCell A s (‖v‖⁻¹ • v)) (hf : ∀ x ∈ S, s ≠ x.1 ∧ s ≠ opposite x.1) :
    let T := insert (s,‖v‖⁻¹ • v) S
    StrictCells A T ∧ rayHull S ⊆ rayHull T ∧ v ∈ rayHull T := by
  let w := ‖v‖⁻¹ • v
  let p : Sign r × Eucl r := (s, w)
  change StrictCells A (insert p S) ∧ rayHull S ⊆ rayHull (insert p S) ∧
    v ∈ rayHull (insert p S)
  have hstrict : ∀ x ∈ insert p S, InCell A x.1 x.2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hcell
    · exact hS.2 x hx
  refine ⟨⟨⟨?_, ?_, ?_⟩, hstrict⟩, ?_, ?_⟩
  · intro x hx
    exact ray_closed_of_strict (hstrict x hx)
  · intro x hx y hy heq
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · rfl
    · exact ((hf y hy).1 heq).elim
    · exact ((hf x hx).1 heq.symm).elim
    · exact hS.1.2.1 x hx y hy heq
  · intro x hx y hy heq
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ray_ne_opposite hr s heq
    · exact (hf y hy).2 heq
    · apply (hf x hx).2
      have heq' : x.1 = opposite s := heq
      rw [heq', ray_opposite_twice]
    · exact hS.1.2.2 x hx y hy heq
  · have hST : (S : Set (Sign r × Eucl r)) ⊆
        (↑(insert p S) : Set (Sign r × Eucl r)) := by
      intro x hx
      exact Finset.mem_insert.mpr (Or.inr hx)
    unfold rayHull
    apply convexHull_mono
    exact Set.union_subset_union (Set.image_mono hST) (Set.image_mono hST)
  · have hp : p ∈ insert p S := Finset.mem_insert_self _ _
    have hw : w ∈ rayHull (insert p S) := by
      unfold rayHull
      apply subset_convexHull ℝ _
      exact Or.inl ⟨p, hp, rfl⟩
    have hnw : -w ∈ rayHull (insert p S) := by
      unfold rayHull
      apply subset_convexHull ℝ _
      exact Or.inr ⟨p, hp, rfl⟩
    have hc : Convex ℝ (rayHull (insert p S)) := convex_convexHull ℝ _
    have hz : (0 : Eucl r) ∈ rayHull (insert p S) := by
      have hz' := hc hw hnw (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simpa only [smul_neg, add_neg_cancel] using hz'
    have hv' := hc hw hz hpos.le (sub_nonneg.mpr hv.le) (by ring)
    simpa only [w, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hpos.ne',
      one_smul] using hv'

end Projection
