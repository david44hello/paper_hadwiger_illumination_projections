-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Orthant
public import HadwigerChromatic.Core.FiberTilt

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem forms_independent {r : ℕ} (A : Forms r) :
    LinearIndependent ℝ (fun i => (LinearMap.proj i).comp A.toLinearMap) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let e : Fin r → ℝ := Pi.single i 1
  have h := DFunLike.congr_fun hc (A.symm e)
  rw [LinearMap.sum_apply] at h
  change (∑ j : Fin r, c j * A (A.symm e) j) = 0 at h
  rw [A.apply_symm_apply, Finset.sum_eq_single i] at h
  · simpa [e] using h
  · intro j _ hji
    simp [e, Pi.single_eq_of_ne hji]
  · simp

theorem cell_iff {r : ℕ} (A : Forms r) (v : Sign r → Eucl r) :
    (∀ s, InCell A s (v s)) ↔
      IsOrthantTransversal (fun i => (LinearMap.proj i).comp A.toLinearMap) v := by
  unfold IsOrthantTransversal InCell
  refine forall_congr' fun s => ?_
  change (‖v s‖ = 1 ∧ ∀ i, if s i then 0 < A (v s) i else A (v s) i < 0) ↔
    (‖v s‖ = 1 ∧ ∀ i, 0 < signVal (s i) * A (v s) i)
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  cases s i <;> simp [signVal]

theorem supported_rotation {r : ℕ} (U : Euc r ≃ₗᵢ[ℝ] Euc r)
    {L : Finset (Euc r)} (hl : L.Nonempty) :
    Supports (↑(L.image U) : Set (Eucl r)) (centeredInradius L) := by
  intro y hy
  have hy' : ‖U.symm y‖ = 1 := (U.symm.norm_map y).trans hy
  obtain ⟨d, hd, h⟩ := exists_mem_ge_centeredInradius hl hy'
  refine ⟨U d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, ?_⟩
  calc
    centeredInradius L ≤ ⟪U.symm y, d⟫ := h
    _ = ⟪U (U.symm y), U d⟫ := (U.inner_map_map (U.symm y) d).symm
    _ = ⟪y, U d⟫ := by rw [U.apply_symm_apply]

end Projection
