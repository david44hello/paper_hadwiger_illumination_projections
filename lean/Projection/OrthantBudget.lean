-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Kernel
public import Projection.FormBridge

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem local_from_cells {n r : ℕ}
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} {p : Euc n} {z₀ : Euc (n+r)} (hz₀ : z₀ ∈ fiber P K p)
    {C : Set (Euc r)} (he : C = ι ⁻¹' fiberInKer P K z₀) (hb : IsConvexBody C)
    {L : Finset (Euc r)} (hne : L.Nonempty) (hu : ∀ u ∈ L, ‖u‖ = 1)
    (hl : IlluminatesSet C L (frontier C)) :
    ∀ z ∈ fiber P K p, ∃ u ∈ L, RelIlluminates (fiber P K p) (ι u) z := by
  have hall : IlluminatesSet C L C := by
    intro x hx
    by_cases hi : x ∈ interior C
    · obtain ⟨u, huL⟩ := hne
      have hnu : u ≠ 0 := by
        intro hzero
        have hnorm := hu u huL
        rw [hzero, norm_zero] at hnorm
        exact zero_ne_one hnorm
      exact ⟨u, huL, illuminates_of_mem_interior hnu hi⟩
    · apply hl x
      rw [hb.frontier_eq_sdiff]
      exact ⟨hx, hi⟩
  subst C
  intro z hz
  let v : LinearMap.ker P :=
    ⟨z - z₀, by rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]⟩
  let x : Euc r := ι.symm v
  have hx : x ∈ ι ⁻¹' fiberInKer P K z₀ := by
    change ι (ι.symm v) ∈ fiberInKer P K z₀
    rw [ι.apply_symm_apply]
    change z₀ + (z - z₀) ∈ K
    rw [add_comm z₀ (z - z₀), sub_add_cancel z z₀]
    exact hz.1
  obtain ⟨u, huL, hill⟩ := hall x hx
  refine ⟨u, huL, ?_⟩
  exact relIlluminates_of_illuminates_fiberInKer P ι hz₀ hz hb hill

end Projection
