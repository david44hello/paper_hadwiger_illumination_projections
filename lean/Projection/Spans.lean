-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.Positive
public import Projection.ExtendLights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n r : ℕ}

/-- For a singleton fiber we use the simplex in the entire kernel. For a
positive-dimensional fiber we complete its relative lights in the orthogonal complement. -/
theorem one_ray_lists (hr : 0 < r) (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (h : OneRay P K) : Tolerates P ι K 0 := by
  refine ⟨le_rfl, half_pos Real.pi_pos, fun z hz hp => (zero_cap_iff hr P ι K z).mpr
    (h z hz hp), ?_⟩
  intro p hp
  rw [Real.sin_zero]
  rcases Nat.eq_zero_or_pos (fiberDim P K p) with hzero|hpos
  · obtain ⟨D, hc, hu, hs⟩ := simplex_spans (⊤ : Submodule ℝ (Euc r))
    obtain ⟨hne, hradius⟩ := positive_radius hr (D := D)
      (fun y hy => hs y (Submodule.mem_top) hy)
    refine ⟨D, ⟨hne, fun u hm => (hu u hm).2, ?_, fun hf => (hf.ne' hzero).elim⟩, hradius⟩
    have hdim : Module.finrank ℝ (vectorSpan ℝ (fiber P K p)) = 0 := hzero
    rw [finrank_top, finrank_euclideanSpace_fin] at hc
    simp only [charge, relCount, hdim, hzero, ↓reduceIte, Nat.sub_zero, Ne.symm hr.ne']
    omega
  · obtain ⟨L, hL, hu, hl⟩ := (fiber_budget P ι hK hr hp.1).2 hpos
    exact complete_span P ι hK hr hp.1 hpos hL hu hl

/-- Theorem 1.5. The first conclusion also applies to complements of
independent sets of vertices. The bound on the illumination of the positive
fibers and the bound on the vertex count are used only in the last conclusion. -/
theorem positive_spans (hn : 1 ≤ n) (hr : 2 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    {V : Finset (Euc n)} (hV : (V : Set (Euc n)) = vertSet (P '' K))
    (h : OneRay P K ∨ ∃ β, Tolerates P ι K β) :
    (∀ S : Finset (Euc n), S ⊆ V →
      (Hits P K S ∨ (∀ p q : vertSet (P '' K), p.1 ∉ S → q.1 ∉ S →
        ¬ (polytopeGraph (P '' K)).Adj p q)) →
      illuminationNumber K ≤ ∑ p ∈ V, if p ∈ S then charge P K p else minLights K (fiber P K p)) ∧
    (∀ p ∈ V, minLights K (fiber P K p) ≤ relCount (fiber P K p)) ∧
    (V.card ≤ 2^n → FiberSharp P ι K → Sharp K) := by
  have hr' : 0 < r := by omega
  have htol : ∃ β, Tolerates P ι K β :=
    h.elim (fun h₀ => ⟨0, one_ray_lists hr' P ι hK h₀⟩) id
  obtain ⟨β, ht⟩ := htol
  refine ⟨fun S hs hh => cap_omission hn hr' P hP ι hK hB hpoly hV ht hs
    (hh.elim id (complement_hits P hB hpoly)), ?_, ?_⟩
  · intro p hp
    have hv : p ∈ vertSet (P '' K) := hV ▸ (show p ∈ (V : Set (Euc n)) from hp)
    exact (fiber_budget P ι hK hr' hv.1).1
  · intro hv hf
    apply cap_rigidity hn hr P hP ι hK hB hpoly _ ht hf
    rwa [← hV, Set.ncard_coe_finset]

end Projection
