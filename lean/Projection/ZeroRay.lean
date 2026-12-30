-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem zero_cap_iff {n r : ℕ} (hr : 1 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    (K : Set (Euc (n+r))) (z : Euc (n+r)) :
    HasCapRadiusBound P K z 0 ↔ (restrictedNormals P K z).Subsingleton := by
  rw [hasCapRadiusBound_iff_cos P (β := 0) le_rfl Real.pi_pos.le]
  simp only [Real.cos_zero]
  constructor
  · rintro ⟨c, hc, hcap⟩
    have heq : ∀ u ∈ restrictedNormals P K z, u = c := by
      intro u hu
      have hu' : ‖u‖ = 1 := hu.1
      have hsq := norm_sub_sq_real u c
      rw [hu', hc] at hsq
      by_contra hne
      have hpos : 0 < ‖u - c‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      linarith only [hsq, hpos, hcap u hu]
    intro u hu v hv
    exact (heq u hu).trans (heq v hv).symm
  · intro hs
    by_cases hne : (restrictedNormals P K z).Nonempty
    · obtain ⟨c, hc⟩ := hne
      have hc' : ‖c‖ = 1 := hc.1
      refine ⟨c, hc', ?_⟩
      intro u hu
      simp [hs hu hc, real_inner_self_eq_norm_sq, hc']
    · refine ⟨ι (EuclideanSpace.single (⟨0, hr⟩ : Fin r) (1 : ℝ)), ?_, ?_⟩
      · simp
      · intro u hu
        exact (hne ⟨u, hu⟩).elim

end Projection
