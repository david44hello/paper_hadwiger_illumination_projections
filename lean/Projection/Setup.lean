-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Mathlib
public import HadwigerChromatic.Core.FiberTiltBridge

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n r d : ℕ}

def Tolerates (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    (K : Set (Euc (n+r))) (β : ℝ) : Prop :=
  0 ≤ β ∧ β < Real.pi / 2 ∧
  (∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β) ∧
  ∀ p ∈ vertSet (P '' K), ∃ D, VertexList P ι K p D ∧ Real.sin β < centeredInradius D

theorem ker_frame (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P) :
    Nonempty (Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) := by
  have hk : Module.finrank ℝ (LinearMap.ker P) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker P
    rw [LinearMap.range_eq_top.mpr hP, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h
    omega
  exact ⟨((stdOrthonormalBasis ℝ (LinearMap.ker P)).reindex (finCongr hk)).repr.symm⟩

end Projection
