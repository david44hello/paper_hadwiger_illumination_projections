-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.OrthantBox
public import Projection.OrthantSave
public import Projection.OrthantBudget
public import Projection.Spans
public import Projection.Achieve

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n r : ℕ}

/-- If no ambient light can be saved over an orthant-transversal fiber,
the fiber is a parallelotope in the given kernel coordinates. -/
theorem forced_box (hr : 2 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K) {p : Euc n}
    (horth : HasFiberOrthantTransversal P K p)
    (hc : 2^r ≤ minLights K (fiber P K p)) : IsBoxFiber P ι K p := by
  obtain ⟨f, z₀, hz₀, hF⟩ := transport_orthantTransversal P ι horth
  by_contra h
  have hnot : ¬ ∃ a b : Fin r → ℝ, (∀ i, a i < b i) ∧
      ι ⁻¹' fiberInKer P K z₀ = {v : Euc r | ∀ i, f i v ∈ Icc (a i) (b i)} := by
    rintro ⟨a,b,hab,he⟩
    exact h ⟨z₀,hz₀,orthant_box hF.1 hab he⟩
  obtain ⟨L, hn, hlt, hu, hl⟩ := save_list hr hF hnot
  have hall := local_from_cells P ι hz₀ rfl hF.2.1 hn hu hl
  exact (hc.trans (finite_tilt P ι hK ⟨_,hz₀.1,hz₀.2⟩ hall)).not_gt hlt

/-- Rigidity from local lists with the full per-vertex budget. -/
theorem budget_rigidity (hn : 1 ≤ n) (hr : 2 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hv : (vertSet (P '' K)).ncard ≤ 2^n)
    {β : ℝ} (hb : 0 ≤ β) (hu : β < Real.pi/2)
    (hcap : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β)
    (hli : ∀ p ∈ vertSet (P '' K), HasLocalList P ι K p β (2^r))
    (hbox : ∀ p ∈ vertSet (P '' K), 2^r ≤ minLights K (fiber P K p) → IsBoxFiber P ι K p) :
    Sharp K := by
  have hr' : 0 < r := by omega
  have hfin : (vertSet (P '' K)).Finite := hpoly.extremePoints_finite
  let V := hfin.toFinset
  have hV : (V : Set (Euc n)) = vertSet (P '' K) := hfin.coe_toFinset
  have hv' : V.card ≤ 2^n := by rwa [← Set.ncard_coe_finset, hV]
  obtain ⟨hbound, hforce⟩ :=
    single_forces hB hpoly hV hv' (C := fun _ => 2^r) (A := fun p => minLights K (fiber P K p))
      (fun _ _ => le_rfl)
      (fun _ hs hh => cap_budget hn hr' P hP ι hK hB hpoly hV hb hu hcap _ hs hh
        (fun p hp => hli p (hfin.mem_toFinset.mp (hs hp))))
  refine ⟨hbound, ?_, fun h => IsParallelotope.illuminationNumber (by omega) h⟩
  intro heq
  have full (p : Euc n) (hp : p ∈ vertSet (P '' K)) :
      2^r ≤ minLights K (fiber P K p) := hforce heq p (hfin.mem_toFinset.mpr hp)
  have box (p : Euc n) (hp : p ∈ vertSet (P '' K)) : IsBoxFiber P ι K p :=
    hbox p hp (full p hp)
  have hprod := product_rigidity hn hr' P hP ι hK hB hpoly box
    (fun p hp _ hx _ hy hne hc =>
      (full p hp).not_gt (box_saving P ι hK (box p hp) hx hy hne hc))
  exact ((illuminationNumber_le_of_isAffineProductWithBox hn hr' hB hpoly hprod).2.2 hv).2.mp heq

end Projection
