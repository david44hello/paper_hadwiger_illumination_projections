-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup
public import Projection.RelFinite
public import Projection.LiftFixed
public import Projection.NormalList
public import Projection.PointLight

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem fiber_budget {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hr : 0 < r) {p : Euc n} (hp : p ∈ P '' K) :
    minLights K (fiber P K p) ≤ relCount (fiber P K p) ∧
    (0 < fiberDim P K p → ∃ L : Finset (Euc r),
      L.card ≤ relCount (fiber P K p) ∧ (∀ d ∈ L, ‖d‖ = 1) ∧
        ∀ z ∈ fiber P K p, ∃ d ∈ L, RelIlluminates (fiber P K p) (ι d) z) := by
  by_cases hz : fiberDim P K p = 0
  · obtain ⟨w, hw⟩ := zero_dim_ambient hr P hK hp hz
    have hsingle : IlluminatesSet K ({w} : Finset (Euc (n+r))) (fiber P K p) := by
      intro z hz'
      exact ⟨w, by simp, hw z hz'⟩
    have hcount : relCount (fiber P K p) = 1 := by
      unfold fiberDim at hz
      unfold relCount
      rw [if_pos hz]
    constructor
    · rw [hcount]
      simpa only [Finset.card_singleton] using minLights_le_of_illuminatesSet hsingle
    · intro hpos
      exact (hpos.ne' hz).elim
  · have hd : 0 < fiberDim P K p := Nat.pos_of_ne_zero hz
    have hc : IsCompact (fiber P K p) := by
      unfold fiber
      exact hK.isCompact.inter_right
        (isClosed_singleton.preimage P.continuous_of_finiteDimensional)
    have hconv : Convex ℝ (fiber P K p) := by
      intro x hx y hy a b ha hb hab
      refine ⟨hK.convex hx.1 hy.1 ha hb hab, ?_⟩
      have hx' : P x = p := hx.2
      have hy' : P y = p := hy.2
      change P (a • x + b • y) = p
      rw [map_add, map_smul, map_smul, hx', hy', ← add_smul, hab, one_smul]
    have hne : (fiber P K p).Nonempty := by
      obtain ⟨z, hzK, hzp⟩ := hp
      exact ⟨z, hzK, hzp⟩
    obtain ⟨D, hD, hill⟩ := rel_attained hc hconv hne hd
    obtain ⟨L, hL, hunit, hl⟩ :=
      normalized_lights P ι hK (p := p) (D := D) hill
    have hbound : L.card ≤ relCount (fiber P K p) := hL.trans hD
    exact ⟨(finite_tilt P ι hK hp (D := L) hl).trans hbound,
      fun _ => ⟨L, hbound, hunit, hl⟩⟩

end Projection
