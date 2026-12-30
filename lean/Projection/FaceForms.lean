-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.LargeFaces
public import Projection.ExtraLights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic
variable {n r p : ℕ}
theorem local_forms (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} {x : Euc n} (hx : HasFiberOrthantTransversal P K x) :
    HasFullFiber P K x ∧ ∃ A : Forms r, ∀ v, Transversal false A v →
      LitAt P ι K x (transversalSet v) := by
  obtain ⟨A, z₀, hz₀, hbody⟩ := coordinates P ι hx
  let C := ι ⁻¹' fiberInKer P K z₀
  have hb : IsConvexBody C := hbody.2.1
  constructor
  · refine ⟨z₀, hz₀, ?_⟩
    have he : ι '' C = fiberInKer P K z₀ := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hy
        obtain ⟨u, rfl⟩ := ι.surjective y
        exact ⟨u, hy, rfl⟩
    rw [← he]
    refine ⟨?_, hb.isCompact.image ι.continuous, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb' hab
      refine ⟨a • u + b • w, hb.1 hu hw ha hb' hab, ?_⟩
      rw [map_add, map_smul, map_smul]
    · have hsub : ι.symm ⁻¹' interior C ⊆ ι '' C := by
        intro y hy
        change ι.symm y ∈ interior C at hy
        exact ⟨ι.symm y, interior_subset hy, ι.apply_symm_apply y⟩
      obtain ⟨u, hu⟩ := hb.interior_nonempty
      refine ⟨ι u, interior_maximal hsub (isOpen_interior.preimage ι.symm.continuous) ?_⟩
      change ι.symm (ι u) ∈ interior C
      rwa [ι.symm_apply_apply]
  · refine ⟨A, ?_⟩
    intro v hv
    have hne : (transversalSet v).Nonempty := by
      unfold transversalSet
      exact ⟨v (fun _ => false),
        Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩
    have hu : ∀ u ∈ transversalSet v, ‖u‖ = 1 := by
      intro u hu
      unfold transversalSet at hu
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
      exact (hv.1 s).1
    refine ⟨hu, ?_, ?_⟩
    · unfold transversalSet
      apply le_trans Finset.card_image_le
      simp [Fintype.card_fun]
    · exact local_from_cells P ι hz₀ rfl hb hne hu
        (hbody.2.2 v ((cell_iff A v).mp hv.1))

end Projection
