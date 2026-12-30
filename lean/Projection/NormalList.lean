-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem normalized_lights {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K) {p : Euc n}
    {D : Finset (Euc (n+r))} (hd : ∀ z ∈ fiber P K p, ∃ u ∈ D, RelIlluminates (fiber P K p) u z) :
    ∃ L : Finset (Euc r), L.card ≤ D.card ∧
      (∀ u ∈ L, ‖u‖ = 1) ∧ (∀ z ∈ fiber P K p, ∃ u ∈ L, RelIlluminates (fiber P K p) (ι u) z) := by
  classical
  let S := D.filter (fun u => u ≠ 0 ∧ u ∈ LinearMap.ker P)
  let f : Euc (n+r) → Euc r := fun u =>
    if h : u ∈ LinearMap.ker P then ‖u‖⁻¹ • ι.symm ⟨u, h⟩ else 0
  have hf (u : Euc (n+r)) (hu : u ∈ LinearMap.ker P) :
      (ι (f u) : Euc (n+r)) = ‖u‖⁻¹ • u := by
    dsimp only [f]
    rw [dif_pos hu, map_smul, ι.apply_symm_apply] <;> rfl
  refine ⟨S.image f, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_, hne, hker⟩ := Finset.mem_filter.mp hu
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hne
    rw [← ι.norm_map (f u)]
    change ‖(ι (f u) : Euc (n+r))‖ = 1
    rw [hf u hker, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  · intro z hz
    obtain ⟨u, hu, hne, t, ht, hmem⟩ := hd z hz
    have hsub : intrinsicInterior ℝ (fiber P K p) ⊆ fiber P K p := by
      apply intrinsicInterior_subset
    have hpz : P z = p := hz.2
    have hpt : P (z + t • u) = p := (hsub hmem).2
    rw [map_add, map_smul, hpz] at hpt
    have hzero : t • P u = 0 :=
      add_left_cancel (hpt.trans (add_zero p).symm)
    have hker : u ∈ LinearMap.ker P :=
      LinearMap.mem_ker.mpr ((smul_eq_zero.mp hzero).resolve_left ht.ne')
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, hne, hker⟩
    refine ⟨f u, Finset.mem_image.mpr ⟨u, huS, rfl⟩, ?_⟩
    rw [hf u hker]
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hne
    refine ⟨smul_ne_zero (inv_ne_zero hn.ne') hne, t * ‖u‖, mul_pos ht hn, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
    exact hmem

end Projection
