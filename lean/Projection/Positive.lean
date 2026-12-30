-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.CapCover
public import Projection.CostBound
public import Projection.FiberSpan
public import Projection.FiberBudget
public import Projection.SingleCard
public import Projection.VertexSave
public import Projection.FaceHit
public import Projection.ZeroRay

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n r : ℕ}

theorem rigidity_from_omission (hn : 1 ≤ n) (hr : 2 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hv : (vertSet (P '' K)).ncard ≤ 2^n)
    (hcount : ∀ {V : Finset (Euc n)}, (V : Set (Euc n)) = vertSet (P '' K) →
      ∀ {S : Finset (Euc n)}, S ⊆ V → Hits P K S →
      illuminationNumber K ≤ ∑ p ∈ V,
        if p ∈ S then charge P K p else minLights K (fiber P K p))
    (hf : FiberSharp P ι K) : Sharp K := by
  have hr' : 0 < r := by omega
  have hfin : (vertSet (P '' K)).Finite := hpoly.extremePoints_finite
  let V := hfin.toFinset
  have hV : (V : Set (Euc n)) = vertSet (P '' K) := hfin.coe_toFinset
  have hv' : V.card ≤ 2^n := by rwa [← Set.ncard_coe_finset, hV]
  have costs (p : Euc n) (hp : p ∈ vertSet (P '' K)) :
      charge P K p ≤ 2^r ∧
      (2^r ≤ relCount (fiber P K p) → IsBoxFiber P ι K p) := by
    have hk := fiber_dim_le P ι hK p
    have zero : fiberDim P K p = 0 → relCount (fiber P K p) = 1 := by
      intro h
      unfold fiberDim at h
      simp only [relCount, h, ↓reduceIte]
    obtain ⟨hc, hmax⟩ := fiber_charge_bound hr hk zero (fun h => (hf p hp h).1)
    refine ⟨hc, fun h => ?_⟩
    obtain ⟨hk',hR⟩ := hmax h
    exact (hf p hp (by omega)).2 hk' hR
  obtain ⟨hbound, hforce⟩ :=
    single_forces hB hpoly hV hv' (C := charge P K) (A := fun p => minLights K (fiber P K p))
      (fun p hp => (costs p (hfin.mem_toFinset.mp hp)).1)
      (fun _ hs hh => hcount hV hs hh)
  refine ⟨hbound, ?_, fun h => IsParallelotope.illuminationNumber (by omega) h⟩
  intro heq
  have full (p : Euc n) (hp : p ∈ vertSet (P '' K)) :
      2^r ≤ minLights K (fiber P K p) := hforce heq p (hfin.mem_toFinset.mpr hp)
  have box (p : Euc n) (hp : p ∈ vertSet (P '' K)) : IsBoxFiber P ι K p :=
    (costs p hp).2 ((full p hp).trans (fiber_budget P ι hK hr' hp.1).1)
  have hprod := product_rigidity hn hr' P hP ι hK hB hpoly box
    (fun p hp _ hx _ hy hne hc =>
      (full p hp).not_gt (box_saving P ι hK (box p hp) hx hy hne hc))
  exact ((illuminationNumber_le_of_isAffineProductWithBox hn hr' hB hpoly hprod).2.2 hv).2.mp heq

/-- The cap version of Theorem 1.5(b). Omitting one vertex forces its ambient
minimum to be maximal, hence its fiber has full dimension and is a box. -/
theorem cap_rigidity (hn : 1 ≤ n) (hr : 2 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hv : (vertSet (P '' K)).ncard ≤ 2^n)
    {β : ℝ} (ht : Tolerates P ι K β) (hf : FiberSharp P ι K) : Sharp K := by
  exact rigidity_from_omission hn hr P hP ι hK hB hpoly hv
    (fun {_} hV {_} hs hh => cap_omission hn (by omega) P hP ι hK hB hpoly hV ht hs hh) hf

end Projection
