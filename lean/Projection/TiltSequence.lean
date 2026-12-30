-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem fixed_fiber_eventually {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    {p : Euc n} {z₀ y : Euc (n+r)} (hz₀ : z₀ ∈ fiber P K p) (hy : y ∈ interior K)
    {L : Finset (Euc r)} {W : Finset (Euc (n+r))}
    (hc : ∀ z ∈ fiber P K p, (∃ w ∈ W, Illuminates K w z) ∨
      ∃ d ∈ L, RelIlluminates (fiber P K p) (ι d) z)
    {z : ℕ → Euc (n+r)} (hz : ∀ i, z i ∈ fiber P K p)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0)) :
    ∃ i, (∃ w ∈ W, Illuminates K w (z i)) ∨
      ∃ d ∈ L, Illuminates K ((ι d : Euc (n+r)) + t i • (y-z₀)) (z i) := by
  have hclosed : IsClosed (P ⁻¹' ({p} : Set (Euc n))) :=
    isClosed_singleton.preimage P.continuous_of_finiteDimensional
  have hcompact : IsCompact (fiber P K p) :=
    hK.isCompact.inter_right hclosed
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hz
  rcases hc x hx with ⟨w, hw, hwx⟩ | ⟨d, hd, hdx⟩
  · have hopen : {u | Illuminates K w u} ∈ 𝓝 x :=
      (isOpen_illuminated_points K w).mem_nhds hwx
    obtain ⟨j, hj⟩ := (hlim.eventually_mem hopen).exists
    exact ⟨φ j, Or.inl ⟨w, hw, hj⟩⟩
  · obtain ⟨U, ε, hU, hxU, hε, htilt⟩ :=
      inward_tilt_relative_fiber P hK hz₀ hy hx (d := ι d) hdx
    have hmem : ∀ᶠ j in atTop, z (φ j) ∈ U :=
      hlim.eventually_mem (hU.mem_nhds hxU)
    have hsmall : ∀ᶠ j in atTop, t (φ j) < ε :=
      (ht0.comp hφ.tendsto_atTop).eventually_mem (Iio_mem_nhds hε)
    obtain ⟨j, hjU, hjε⟩ := (hmem.and hsmall).exists
    exact ⟨φ j, Or.inr ⟨d, hd,
      htilt (t (φ j)) (ht (φ j)) hjε (z (φ j)) ⟨hz (φ j), hjU⟩⟩⟩

end Projection
