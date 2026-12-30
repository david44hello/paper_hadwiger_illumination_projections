-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Composition

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- Every vertex of an affine binary polytope is one of the images of the
cube corners. Full vertex count forces the whole affine cube. -/
theorem binary_count {n : ℕ} {B : Set (Euc n)} (hB : IsAffineBinaryPolytope B) :
    (vertSet B).ncard ≤ 2^n ∧
    ((vertSet B).ncard = 2^n → IsParallelotope B) := by
  obtain ⟨_, hp, e, B', he, hb⟩ := hB
  have sub : vertSet B ⊆ e '' (unitCube n).extremePoints ℝ := by
    intro x hx
    have hx' : x ∈ e '' B' := by rw [he]; exact hx.1
    obtain ⟨u, hu, rfl⟩ := hx'
    have hv : u ∈ vertSet B' := by
      refine ⟨hu, ?_⟩
      rintro y hy z hz ⟨a,b,ha,hb',h₁,h₂⟩
      apply e.injective
      apply hx.2
      · rw [← he]; exact Set.mem_image_of_mem _ hy
      · rw [← he]; exact Set.mem_image_of_mem _ hz
      · refine ⟨a,b,ha,hb',h₁,?_⟩
        have he' (v : Euc n) : e v = e.linear v + e 0 := by
          simpa [vadd_eq_add] using e.map_vadd' (0 : Euc n) v
        rw [← h₂, he' (a • y + b • z), he' y, he' z, map_add, map_smul, map_smul]
        have hc : a • e 0 + b • e 0 = e 0 := by rw [← add_smul, h₁, one_smul]
        rw [smul_add, smul_add]
        conv_rhs => rw [← hc]
        abel
    refine ⟨u, ?_, rfl⟩
    rw [unitCube_extremePoints_eq]
    refine ⟨fun i => decide (u i = 1), ?_⟩
    ext i
    rcases hb _ hv i with h | h <;> simp [cubeCorner,h]
  have hcard : (e '' (unitCube n).extremePoints ℝ).ncard = 2^n := by
    rw [Set.ncard_image_of_injective _ e.injective, unitCube_extremePoints_eq,
      Set.ncard_range_of_injective (cubeCorner_injective n)]
    simp [Nat.card_eq_fintype_card, Fintype.card_fun]
  have hfin := (unitCube_isPolytope n).extremePoints_finite.image e
  refine ⟨(Set.ncard_le_ncard sub hfin).trans hcard.le, fun h => ⟨e, ?_⟩⟩
  have hEq := Set.eq_of_subset_of_ncard_le sub (hcard.le.trans h.ge) hfin
  calc
    e '' unitCube n = e '' convexHull ℝ ((unitCube n).extremePoints ℝ) := by
      rw [(unitCube_isPolytope n).convexHull_extremePoints]
    _ = convexHull ℝ (e '' (unitCube n).extremePoints ℝ) :=
      AffineMap.image_convexHull e.toAffineMap _
    _ = B := by rw [← hEq]; exact hp.convexHull_extremePoints

theorem base_count {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)}
    (hq : IsCombinatorialCube B ∨ IsAffineBinaryPolytope B) :
    (vertSet B).ncard ≤ 2^n :=
  hq.elim (fun hc => (ThreeDim.marked_of_combinatorialCube hn hc).1.le)
    (fun hb => (binary_count hb).1)

end Projection
