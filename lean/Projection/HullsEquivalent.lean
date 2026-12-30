-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.IntervalHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

theorem hull_from_intervals (hP : Function.Surjective P) (hQ : IsConvexBody Q)
    (hB : IsConvexBody B) (hp : IsPolytope B)
    (a d : vertSet B → Euc (n+1)) (ha : ∀ u, P (a u) = u.val) (hd : ∀ u, P (d u) = u.val)
    (he : Q = convexHull ℝ (⋃ u, segment ℝ (a u) (d u))) :
    IntervalHull P Q B := by
  letI : Fintype (vertSet B) := hp.extremePoints_finite.fintype
  let S : Set (Euc (n+1)) := Set.range a ∪ Set.range d
  have hfin : S.Finite :=
    (Set.finite_range a).union (Set.finite_range d)
  have hS : S ⊆ ⋃ u, segment ℝ (a u) (d u) := by
    rintro z (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact Set.mem_iUnion.mpr ⟨u, left_mem_segment ℝ (a u) (d u)⟩
    · exact Set.mem_iUnion.mpr ⟨u, right_mem_segment ℝ (a u) (d u)⟩
  have hQS : Q = convexHull ℝ S := by
    rw [he]
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ S)
      intro z hz
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hz
      have hau : a u ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (Or.inl ⟨u, rfl⟩)
      have hdu : d u ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (Or.inr ⟨u, rfl⟩)
      exact (convex_convexHull ℝ S).segment_subset hau hdu hu
    · apply convexHull_mono
      exact hS
  have hpoly : IsPolytope Q := by
    refine ⟨hfin.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    exact hQS
  have hgen : S ⊆ Q := by
    rw [hQS]
    exact subset_convexHull ℝ S
  have hvertex : ∀ z ∈ S, P z ∈ vertSet B := by
    rintro z (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · rw [ha u]
      exact u.property
    · rw [hd u]
      exact u.property
  have hpre : Convex ℝ (P ⁻¹' B) := by
    intro x hx y hy c e hc he' hce
    change P (c • x + e • y) ∈ B
    rw [map_add, map_smul, map_smul]
    exact hB.convex (show P x ∈ B from hx) (show P y ∈ B from hy) hc he' hce
  have hsub : Q ⊆ P ⁻¹' B := by
    rw [hQS]
    refine convexHull_min ?_ hpre
    intro z hz
    exact (hvertex z hz).1
  have himage : P '' Q = B := by
    apply Set.Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact hsub hz
    · calc
        B = convexHull ℝ (vertSet B) := hp.convexHull_extremePoints.symm
        _ ⊆ P '' Q := by
          refine convexHull_min ?_ (hQ.convex.linear_image P)
          intro p hp'
          let u : vertSet B := ⟨p, hp'⟩
          exact ⟨a u, hgen (Or.inl ⟨u, rfl⟩), ha u⟩
  have hext : (convexHull ℝ S).extremePoints ℝ ⊆ S := by
    apply extremePoints_convexHull_subset
  refine ⟨hP, hQ, hB, hpoly, hp, himage, ?_⟩
  intro z hz
  apply hvertex z
  apply hext
  rw [← hQS]
  exact hz

end Projection
