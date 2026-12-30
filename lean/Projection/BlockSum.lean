-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Blocks

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem reverseIndex_injective {r h k : ℕ} (hk : h+k ≤ r) :
    Function.Injective (ReverseIndex hk) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Fin.val hij
  simp only [ReverseIndex] at hv
  omega

private theorem block_indices {r h k : ℕ} (hk : h+k ≤ r) :
    Finset.univ.filter (fun i : Fin r => r ≤ h+k+i.val) =
      (Finset.univ.filter (fun i : Fin r => r ≤ h+i.val)) ∪
        (Finset.univ.image (ReverseIndex hk)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image]
  constructor
  · intro hi
    by_cases hold : r ≤ h+i.val
    · exact Or.inl hold
    · right
      refine ⟨⟨r - (h+1+i.val), by omega⟩, ?_⟩
      apply Fin.ext
      simp only [ReverseIndex]
      omega
  · rintro (hi | ⟨j, rfl⟩)
    · omega
    · simp only [ReverseIndex]
      omega

private theorem block_disjoint {r h k : ℕ} (hk : h+k ≤ r) :
    Disjoint (Finset.univ.filter (fun i : Fin r => r ≤ h+i.val))
      (Finset.univ.image (ReverseIndex hk)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
  have hle := (Finset.mem_filter.mp hi).2
  simp only [ReverseIndex] at hle
  omega

theorem block_sum {r h k : ℕ} (e : OrthonormalBasis (Fin r) ℝ (Eucl r))
    (hk : h+k ≤ r) (y : Eucl r) :
    let z : Eucl k := WithLp.toLp 2 (fun i => ⟪y, e (ReverseIndex hk i)⟫)
    energy e (h+k) y = energy e h y + ‖z‖^2 ∧
      ∀ x : Eucl k, ⟪y,embedBlock e hk x⟫ = ⟪z,x⟫ := by
  intro z
  constructor
  · have hz : ‖z‖^2 = ∑ i : Fin k, ⟪y, e (ReverseIndex hk i)⟫^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl ?_
      intro i _
      change ‖z i‖ ^ 2 = (z i) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    unfold energy
    rw [block_indices hk, Finset.sum_union (block_disjoint hk),
      Finset.sum_image (reverseIndex_injective hk).injOn, hz]
  · intro x
    rw [embedBlock, inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    change ⟪y, x i • e (ReverseIndex hk i)⟫ =
      ⟪⟪y, e (ReverseIndex hk i)⟫, x i⟫
    simp only [inner_smul_right, Real.inner_apply, mul_comm]

theorem energy_end {r : ℕ} (e : OrthonormalBasis (Fin r) ℝ (Eucl r)) (y : Eucl r) :
    energy e r y = ‖y‖^2 := by
  have hf : Finset.univ.filter (fun i : Fin r => r ≤ r+i.val) =
      Finset.univ := by
    ext i
    simp [Nat.le_add_right]
  unfold energy
  rw [hf]
  calc
    _ = ∑ i : Fin r, ‖e.repr y i‖ ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs,
        real_inner_comm]
    _ = ‖e.repr y‖ ^ 2 := (EuclideanSpace.norm_sq_eq (e.repr y)).symm
    _ = ‖y‖ ^ 2 := by rw [e.repr.norm_map]

end Projection
