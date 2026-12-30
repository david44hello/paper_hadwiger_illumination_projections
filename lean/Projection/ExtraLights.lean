-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HighRank

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n r m : ℕ}

theorem combine_lights {γ : ℝ} {A : Forms r} {v : Sign r → Eucl r}
    {S : Finset (Eucl r)} (hv : Transversal false A v) (hS : Extras false m S)
    (hs : Supports (Set.range v ∪ (S : Set (Eucl r))) γ) (hr : 1 ≤ r) :
    let L := transversalSet v ∪ S
    L.Nonempty ∧ (∀ u ∈ L, ‖u‖ = 1) ∧ L.card ≤ 2^r + m ∧ γ ≤ centeredInradius L := by
  let L := transversalSet v ∪ S
  have hn : L.Nonempty := ⟨v (fun _ => true), Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  refine ⟨hn, ?_, ?_, le_centeredInradius_of_forall hr hn ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
      exact (hv.1 s).1
    · exact hS.2.1 u h
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hS.1)
    exact Finset.card_image_le.trans (by simp [Sign, Fintype.card_fun])
  · intro y hy
    obtain ⟨u, hu, h⟩ := hs y hy
    exact ⟨u, by simpa [L,transversalSet,Set.mem_range] using hu, h⟩

theorem orthant_list (hr : 0 < r) (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    {K : Set (Euc (n+r))} {p : Euc n} (h : HasFiberOrthantTransversal P K p)
    {β : ℝ} (hg : Real.sin β < radius false r 1 m) :
    HasLocalList P ι K p β (2^r + m) := by
  obtain ⟨A,z₀,hz₀,hF⟩ := coordinates P ι h
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hg
  obtain ⟨v,S,hv,hS,hs⟩ := get_lights hr hγ' A
  obtain ⟨hn,hu,hc,hρ⟩ := combine_lights hv hS hs hr
  have hcover := hF.2.2 v ((cell_iff A v).mp hv.1)
  have hn' : (transversalSet v).Nonempty :=
    ⟨v (fun _ => true), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hrel := local_from_cells P ι hz₀ rfl hF.2.1 hn'
    (fun u h => hu u (Finset.mem_union_left _ h)) hcover
  refine ⟨_, ∅, hu, ?_, by simpa using hc, hn, hγ.trans_le hρ⟩
  intro z hz
  obtain ⟨d, hd, hlight⟩ := hrel z hz
  exact Or.inr ⟨d, Finset.mem_union_left _ hd, hlight⟩

/-- Finite-dimensional estimate with m additional directions per vertex. -/
theorem extra_lights (hn : 1 ≤ n) (hr : 0 < r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hf : ∀ p ∈ vertSet (P '' K), HasFiberOrthantTransversal P K p)
    {β : ℝ} (hb : 0 ≤ β) (hu : β < Real.pi/2)
    (hcap : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β)
    (hg : Real.sin β < radius false r 1 m) :
    illuminationNumber K ≤ (2^r + m) * (vertSet (P '' K)).ncard := by
  obtain ⟨ι⟩ := ker_frame P hP
  have hfin : (vertSet (P '' K)).Finite := hpoly.extremePoints_finite
  let V := hfin.toFinset
  have hV : (V : Set (Euc n)) = vertSet (P '' K) := hfin.coe_toFinset
  have hhit : Hits P K V := by
    intro x hx hnv
    obtain ⟨q, hq, hface⟩ := hit_erase hB hpoly hV 0 x hx hnv
    exact ⟨q, (Finset.mem_erase.mp hq).2, hface⟩
  refine (cap_budget hn hr P hP ι hK hB hpoly hV hb hu hcap (fun _ => 2^r+m)
    (Finset.Subset.refl V) hhit
    (fun p hp => orthant_list hr P ι (hf p (hfin.mem_toFinset.mp hp)) hg)).trans ?_
  rw [← hV, Set.ncard_coe_finset, Nat.mul_comm (2^r+m)]
  have hsum : (∑ _p ∈ V, ((2 : ℕ)^r + m)) = V.card * (2^r + m) := by simp
  rw [← hsum]
  apply Finset.sum_le_sum
  intro p hp
  simp [hp]

/-- Dimension-only cap theorem for orthant-transversal fibers at any
radius strictly below the single-system threshold. -/
theorem orthant_rigidity (hn : 1 ≤ n) (hr : 2 ≤ r)
    (P : Euc (n+r) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+r))} (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hv : (vertSet (P '' K)).ncard ≤ 2^n)
    (hf : ∀ p ∈ vertSet (P '' K), HasFiberOrthantTransversal P K p)
    {β : ℝ} (hb : 0 ≤ β) (hu : β < Real.pi/2)
    (hcap : ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → HasCapRadiusBound P K z β)
    (hg : Real.sin β < single false r) : Sharp K := by
  obtain ⟨ι⟩ := ker_frame P hP
  exact budget_rigidity hn hr P hP ι hK hB hpoly hv hb hu hcap
    (fun p hp => orthant_list (by omega) P ι (hf p hp) (m := 0) hg)
    (fun p hp => forced_box hr P ι hK (hf p hp))

end Projection
