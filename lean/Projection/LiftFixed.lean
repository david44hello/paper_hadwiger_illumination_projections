-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem finite_tilt {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    {p : Euc n} (hp : p ∈ P '' K) {D : Finset (Euc r)}
    (hl : ∀ z ∈ fiber P K p, ∃ d ∈ D, RelIlluminates (fiber P K p) (ι d) z) :
    minLights K (fiber P K p) ≤ D.card := by
  classical
  obtain ⟨z₀, hz₀K, hz₀p⟩ := hp
  have hz₀ : z₀ ∈ fiber P K p := ⟨hz₀K, hz₀p⟩
  obtain ⟨y, hy⟩ := hK.interior_nonempty
  have hcompact : IsCompact (fiber P K p) := by
    unfold fiber
    exact hK.isCompact.inter_right
      (isClosed_singleton.preimage P.continuous_of_finiteDimensional)
  have hlocal : ∀ z : ↥(fiber P K p),
      ∃ (U : Set (Euc (n+r))) (δ : ℝ) (d : Euc r),
        IsOpen U ∧ z.val ∈ U ∧ 0 < δ ∧ d ∈ D ∧
        ∀ ε : ℝ, 0 < ε → ε < δ →
          ∀ w ∈ fiber P K p ∩ U,
            Illuminates K ((ι d : Euc (n+r)) + ε • (y - z₀)) w := by
    intro z
    obtain ⟨d, hd, hrel⟩ := hl z.val z.property
    obtain ⟨U, δ, hU, hzU, hδ, ht⟩ :=
      inward_tilt_relative_fiber P hK hz₀ hy z.property (d := ι d) hrel
    exact ⟨U, δ, d, hU, hzU, hδ, hd, ht⟩
  choose U δ d h using hlocal
  have hcover : fiber P K p ⊆ ⋃ z, U z := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, (h ⟨w, hw⟩).2.1⟩
  obtain ⟨s, hs⟩ :=
    hcompact.elim_finite_subcover U (fun z => (h z).1) hcover
  have hsub : ∀ w ∈ fiber P K p, ∃ z ∈ s, w ∈ U z := by
    intro w hw
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs hw)
    obtain ⟨hzs, hwz⟩ := Set.mem_iUnion.mp hz
    exact ⟨z, hzs, hwz⟩
  obtain ⟨i, his, _⟩ := hsub z₀ hz₀
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image s δ ⟨i, his⟩
  have hδj : 0 < δ j := (h j).2.2.1
  obtain ⟨ε, hε, hεlt⟩ := exists_between hδj
  let f : Euc r → Euc (n+r) :=
    fun u => (ι u : Euc (n+r)) + ε • (y - z₀)
  have hIll : IlluminatesSet K (D.image f) (fiber P K p) := by
    intro w hw
    obtain ⟨z, hzs, hwz⟩ := hsub w hw
    obtain ⟨_, _, _, hd, ht⟩ := h z
    have hεδ : ε < δ z := lt_of_lt_of_le hεlt (hmin z hzs)
    exact ⟨f (d z), Finset.mem_image.mpr ⟨d z, hd, rfl⟩,
      ht ε hε hεδ w ⟨hw, hwz⟩⟩
  exact (minLights_le_of_illuminatesSet hIll).trans Finset.card_image_le

end Projection
