-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Slots
public import Projection.TwoLists

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

variable {b : ℕ}

/-- The common counting argument for both removal rules in Theorem 1.2(b). -/
theorem interval_remove (hn : 1 ≤ n) (H : IntervalHull P Q B)
    {T : Finset (vertSet B)} {χ : vertSet B → Bool} (hT : ProperOnSingles H T χ)
    {color : vertSet B → Bool} {ec : Fin b → Bool} {ed : Fin b → Euc n}
    {D : Finset (vertSet B × Bool)} (hD : D ⊆ marks H.singles T χ)
    (hkeep : Survives B color ec ed D) :
    ∃ k, HasTwoListBaseCover Q k ∧ 2 * slack B b - T.card + D.card ≤ slack Q k := by
  obtain ⟨ι⟩ := ker_frame (r := 1) P H.onto
  let v := ι (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨s,hs,hinj⟩ := endpoint_tags H v hv
  have hb := slot_bound H s hinj
  have hc := slot_count (b := b) H T χ D
  have hsur : ∀ x, ∃ y, P y = x := H.onto
  choose lift hlift using hsur
  have hex (p : vertSet B) : ∃ u, Illuminates B u p.val := by
    have hp : p.val ∈ vertSet (P '' Q) := by rw [H.image]; exact p.2
    have hbody : IsConvexBody (P '' Q) := H.image.symm ▸ H.target
    have hpoly : IsPolytope (P '' Q) := H.image.symm ▸ H.basePoly
    obtain ⟨z,_,y,_,hu,_⟩ := exists_vertex_inward_lift hn P H.onto H.source hbody hpoly hp
    rw [H.image] at hu
    exact ⟨_,hu⟩
  choose d hd using hex
  have hfixed (p : vertSet B) :
      ∃ u, p ∈ H.singles → ∀ z ∈ fiber P Q p.val, Illuminates Q u z := by
    by_cases h : p ∈ H.singles
    · have hp : p.val ∈ vertSet (P '' Q) := by rw [H.image]; exact p.2
      obtain ⟨u,hu⟩ := collapsed_light P H.onto H.source hp ((H.mem_singles p).mp h)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose f hf using hfixed
  have hsingle (x : vertSet Q) (hx : H.base x ∈ H.singles) : Illuminates Q (f (H.base x)) x.val :=
    hf (H.base x) hx x.val ⟨x.2.1,rfl⟩
  have he := slot_endpoint H hT color d ec ed f v lift hv hlift hd hsingle D hD hs
  obtain ⟨k,hk,hcard⟩ := realize H.source H.poly (slotList H b T χ D) slotColor
    (slotDirection color d ec ed f v lift) (pickSlot H χ color s)
    (picks_injective H χ color hinj) (fun x => (he x).1) (fun x => (he x).2)
    (slot_edge H hT color d ec ed f v lift hv hlift hd hsingle D hD hkeep hs hinj)
  refine ⟨k,hk,?_⟩
  unfold slack
  rw [pow_succ]
  omega

theorem interval_groups (hn : 1 ≤ n) (H : IntervalHull P Q B)
    {T : Finset (vertSet B)} {χ : vertSet B → Bool} (hT : ProperOnSingles H T χ)
    {color : vertSet B → Bool} {ec : Fin b → Bool} {ed : Fin b → Euc n}
    (hpair : PairSource B color ec ed) :
    ∃ k, HasTwoListBaseCover Q k ∧
      2*slack B b - T.card + (groups H.singles T χ color).card ≤ slack Q k := by
  obtain ⟨D,hD,hcard,hone⟩ := group_pick H.singles T χ color
  rw [← hcard]
  exact interval_remove hn H hT hD (survives_groups H.target hpair hone)

/-- In a bipartite base the deletion number of every induced subgraph is zero. -/
theorem bipartite_columns (hn : 1 ≤ n) (H : IntervalHull P Q B)
    (color : vertSet B → Bool)
    (hcolor : ∀ u v, (polytopeGraph B).Adj u v → color u ≠ color v)
    (χ : vertSet B → Bool) (hχ : ProperOnSingles H ∅ χ) :
    ∃ k, HasTwoListBaseCover Q k ∧
      2*slack B 0 + (groups H.singles ∅ χ color).card ≤ slack Q k := by
  simpa using interval_groups hn H hχ (bipartite_source H.target H.basePoly color hcolor)

theorem bipartite_saving (hn : 1 ≤ n) (H : IntervalHull P Q B)
    (color : vertSet B → Bool)
    (hcolor : ∀ u v, (polytopeGraph B).Adj u v → color u ≠ color v)
    (hv : (vertSet B).ncard ≤ 2^n) (hz : H.singles.Nonempty)
    (L : Euc (n+2) →ₗ[ℝ] Euc (n+1)) (hL : Function.Surjective L)
    {K : Set (Euc (n+2))} (hK : IsConvexBody K) (he : L '' K = Q) :
    illuminationNumber K + (shortCount L K + 1)/2 < 2^(n+2) := by
  have ht : ProperOnSingles H ∅ color :=
    ⟨Finset.empty_subset _,fun x _ y _ _ _ h => hcolor x y h⟩
  obtain ⟨k,hk,hs⟩ := bipartite_columns hn H color hcolor color ht
  have hpos : 0 < (groups H.singles ∅ color color).card := by
    obtain ⟨x,hx⟩ := hz
    exact Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem _
      (show (x,color x) ∈ marks H.singles ∅ color from
        (marks_mem (Finset.empty_subset _) _ _ _).mpr ⟨hx,Or.inr rfl⟩)⟩
  have hq : IsPolytope (L '' K) := he.symm ▸ H.poly
  have hcover : HasTwoListBaseCover (L '' K) k := by rw [he]; exact hk
  have h := lift_two_lists L hL hK hq hcover
  rw [he] at h
  have hb : 0 ≤ slack B 0 := by
    have h' : ((vertSet B).ncard:ℤ) ≤ (2:ℤ)^n := by exact_mod_cast hv
    unfold slack
    omega
  have hq' : 0 < slack Q k := by omega
  have hpow : (2:ℤ)^(n+1) = ((2^(n+1):ℕ):ℤ) := by push_cast; rfl
  unfold slack at hq'
  rw [hpow] at hq'
  rw [pow_succ]
  omega

end Projection
