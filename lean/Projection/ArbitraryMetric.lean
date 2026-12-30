-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.MetricMargin
public import Projection.Spans

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n r : ℕ}

theorem transported_margin {P : Euc (n+r) →ₗ[ℝ] Euc n}
    (T : Euc r ≃ₗ[ℝ] LinearMap.ker P) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} {β : ℝ}
    (hb : 0 ≤ β) (hu : β < Real.pi/2)
    (hcap : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → FrameCap P T K z β)
    {D : Finset (Euc r)} (hd : D.Nonempty) (hn : ∀ d ∈ D, ‖d‖ = 1)
    (hg : Real.sin β < centeredInradius D) : Margin P ι K (D.image (renorm T ι)) := by
  obtain ⟨δ, hδ, h⟩ := scale_margin T ι (margin_positive hb hu hg)
  refine ⟨δ, hδ, ?_⟩
  intro z hz hz'
  obtain ⟨c, hc, hnorm⟩ := hcap z hz hz'
  obtain ⟨d, hD, hneg⟩ := direction_in_cap hb hu hd hn hg hc
  refine ⟨renorm T ι d, Finset.mem_image_of_mem _ hD, ?_⟩
  intro u hu'
  obtain ⟨a, ha, hcos, l, hl, hpair⟩ := hnorm u hu'
  exact h u a d l hu'.1 ha (hn d hD) hl hpair (hneg a ha hcos)

theorem frame_lists (hr : 0 < r) {P : Euc (n+r) →ₗ[ℝ] Euc n}
    (T : Euc r ≃ₗ[ℝ] LinearMap.ker P) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    {β : ℝ} (ht : FramedTolerance P T K β) {p : Euc n} (hp : p ∈ vertSet (P '' K)) :
    MarginList P ι K p (charge P K p) := by
  obtain ⟨D, hd, hn, hg, hc, hl⟩ := ht.2.2.2 p hp
  have hm := transported_margin T ι ht.1 ht.2.1 ht.2.2.1 hd hn hg
  have hu : ∀ v ∈ D.image (renorm T ι), ‖v‖ = 1 := by
    intro v hv
    obtain ⟨d,hD,rfl⟩ := Finset.mem_image.mp hv
    exact renorm_unit T ι (hn d hD)
  by_cases hzero : fiberDim P K p = 0
  · obtain ⟨w, hw⟩ := zero_dim_ambient hr P hK hp.1 hzero
    refine ⟨_, {w}, hu, fun z hz => Or.inl ⟨w, by simp, hw z hz⟩, ?_, hm⟩
    simp only [Finset.card_singleton]
    exact (Nat.add_le_add_right Finset.card_image_le 1).trans (by simpa [hzero] using hc)
  · refine ⟨_, ∅, hu, ?_, ?_, hm⟩
    · intro z hz
      obtain ⟨d,hD,h⟩ := hl (Nat.pos_of_ne_zero hzero) z hz
      exact Or.inr ⟨_, Finset.mem_image_of_mem _ hD, renorm_rel T ι (hn d hD) h⟩
    · rw [Finset.card_empty, Nat.add_zero]
      exact Finset.card_image_le.trans (by simpa [hzero] using hc)

/-- Theorem 1.5 for any choice of Euclidean structure on the kernel.
The chosen metric is expressed by T. The auxiliary isometry ι serves only
to express when a fiber is an affine cube. -/
theorem positive_spans_any_metric (hn : 1 ≤ n) (hr : 2 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) (T : Euc r ≃ₗ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    {V : Finset (Euc n)} (hV : (V : Set (Euc n)) = vertSet (P '' K))
    (h : OneRay P K ∨ ∃ β, FramedTolerance P T K β) :
    (∀ S : Finset (Euc n), S ⊆ V →
      (Hits P K S ∨ (∀ p q : vertSet (P '' K), p.1 ∉ S → q.1 ∉ S →
        ¬ (polytopeGraph (P '' K)).Adj p q)) →
      illuminationNumber K ≤ ∑ p ∈ V, if p ∈ S then charge P K p else minLights K (fiber P K p)) ∧
    (∀ p ∈ V, minLights K (fiber P K p) ≤ relCount (fiber P K p)) ∧
    (V.card ≤ 2^n → FiberSharp P ι K → Sharp K) := by
  rcases h with h | ⟨β, ht⟩
  · exact positive_spans hn hr P hP ι hK hB hpoly hV (Or.inl h)
  have hr' : 0 < r := by omega
  have estimate {V : Finset (Euc n)} (hv : (V : Set (Euc n)) = vertSet (P '' K))
      {S : Finset (Euc n)} (hs : S ⊆ V) (hh : Hits P K S) :
      illuminationNumber K ≤ ∑ p ∈ V, if p ∈ S then charge P K p else minLights K (fiber P K p) := by
    apply margin_budget hn hr' P hP ι hK hB hpoly hv (charge P K) hs hh
    intro p hp
    exact frame_lists hr' T ι hK ht (by rw [← hv]; exact hs hp)
  refine ⟨fun _ hs hh => estimate hV hs (hh.elim id (complement_hits P hB hpoly)), ?_, ?_⟩
  · intro p hp
    have hv : p ∈ vertSet (P '' K) := by rw [← hV]; exact hp
    exact (fiber_budget P ι hK hr' hv.1).1
  · intro hv hf
    refine rigidity_from_omission hn hr P hP ι hK hB hpoly ?_ (fun {_} h' {_} hs hh => estimate h' hs hh) hf
    rwa [← hV, Set.ncard_coe_finset]

end Projection
