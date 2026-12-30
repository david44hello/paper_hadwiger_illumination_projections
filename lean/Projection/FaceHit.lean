-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

theorem complement_hits {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n) {K : Set (Euc (n+r))}
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K)) {S : Finset (Euc n)}
    (hind : ∀ p q : vertSet (P '' K), p.1 ∉ S → q.1 ∉ S → ¬ (polytopeGraph (P '' K)).Adj p q) :
    Hits P K S := by
  intro x hx hx_nv
  have hsub : {z ∈ K.extremePoints ℝ | P z ∉ vertSet (P '' K)} ⊆ K := by
    intro z hz
    exact hz.1.1
  have hxB : x ∈ P '' K :=
    closure_minimal (Set.image_mono hsub) hB.isClosed hx
  obtain ⟨p, q, hpq, hp, hq⟩ :=
    exists_edge_in_minExposedFace hB hpoly hxB hx_nv
  by_cases hpS : p.1 ∈ S
  · exact ⟨p.1, hpS, hp⟩
  · have hqS : q.1 ∈ S := by
      by_contra hqS
      exact hind p q hpS hqS hpq
    exact ⟨q.1, hqS, hq⟩

end Projection
