-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Frames
public import Projection.CapCover
public import Projection.FiberBudget

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r k : ℕ}
theorem ambient_frame (hr : 0 < r) (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    {p : Euc n} (hp : p ∈ P '' K)
    {β R : ℝ} (hR : FrameBound r k R) (ht : Real.sin β < R)
    (hs : relCount (fiber P K p) + k ≤ 2^r) (hk : 0 < k) :
    HasLocalList P ι K p β (2^r) ∧ minLights K (fiber P K p) < 2^r := by
  have hmin := (fiber_budget P ι hK hr hp).1
  have hbudget : minLights K (fiber P K p) + k ≤ 2^r :=
    (Nat.add_le_add_right hmin k).trans hs
  refine ⟨?_, by omega⟩
  letI : NeZero (n+r) := ⟨by omega⟩
  have hsub : fiber P K p ⊆ K := fun _ hz => hz.1
  obtain ⟨W, hWcard, hW⟩ := exists_minLights_attained hK hsub
  obtain ⟨t, hβt, htR⟩ := exists_between ht
  obtain ⟨D, hne, hcard, hunit, _, hsupp⟩ := hR t htR
  have hrad : t ≤ centeredInradius D :=
    le_centeredInradius_of_forall hr hne hsupp
  refine ⟨D, W, hunit, ?_, ?_, hne, lt_of_lt_of_le hβt hrad⟩
  · intro z hz
    exact Or.inl (hW z hz)
  · rw [hWcard, Nat.add_comm]
    exact (Nat.add_le_add_left hcard _).trans hbudget

end Projection
