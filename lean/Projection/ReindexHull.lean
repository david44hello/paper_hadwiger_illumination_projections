-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Restriction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem relabel_bits {n : ℕ} (e : Equiv.Perm (Fin n)) (V : Finset (Corner n)) :
    ∃ L : Euc n ≃ᵃ[ℝ] Euc n, L '' convexHull ℝ (bits '' (V : Set (Corner n))) =
      convexHull ℝ (bits '' (↑(V.image (fun A => A.map e.symm.toEmbedding)) : Set (Corner n))) := by
  let T : Euc n ≃ₗ[ℝ] Euc n :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x (e i))
      invFun := fun x => WithLp.toLp 2 (fun i => x (e.symm i))
      left_inv := by
        intro x
        ext i
        change x (e (e.symm i)) = x i
        rw [e.apply_symm_apply]
      right_inv := by
        intro x
        ext i
        change x (e.symm (e i)) = x i
        rw [e.symm_apply_apply]
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  let L : Euc n ≃ᵃ[ℝ] Euc n := T.toAffineEquiv
  have hbits : ∀ A : Corner n, L.toAffineMap (bits A) = bits (A.map e.symm.toEmbedding) := by
    intro A
    ext i
    change (if e i ∈ A then (1 : ℝ) else 0) =
      (if i ∈ A.map e.symm.toEmbedding then (1 : ℝ) else 0)
    have hi : i ∈ A.map e.symm.toEmbedding ↔ e i ∈ A := by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        change e (e.symm j) ∈ A
        rwa [e.apply_symm_apply]
      · intro h
        exact ⟨e i, h, e.symm_apply_apply i⟩
    simp only [hi]
  refine ⟨L, ?_⟩
  change L.toAffineMap '' convexHull ℝ (bits '' (V : Set (Corner n))) = _
  rw [AffineMap.image_convexHull, Finset.coe_image, Set.image_image, Set.image_image]
  exact congrArg (fun f : Corner n → Euc n =>
    convexHull ℝ (f '' (V : Set (Corner n)))) (funext hbits)

end Projection
