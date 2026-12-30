-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Columns
public import Projection.Binary

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n} {K : Set (Euc (n+1))}

/-- If no two collapsed columns share an edge, one light per collapsed
column and a steep pair per remaining column suffice. -/
theorem independent_zeros (hn : 1 ≤ n) (hP : Function.Surjective P)
    (hK : IsConvexBody K) (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hind : ∀ p q : vertSet (P '' K), (polytopeGraph (P '' K)).Adj p q →
       0 < width P K p.1 ∨ 0 < width P K q.1) :
    illuminationNumber K + {p ∈ vertSet (P '' K) | ¬ 0 < width P K p}.ncard ≤
      2 * (vertSet (P '' K)).ncard := by
  let V := vertSet (P '' K)
  letI : Fintype V := hpoly.extremePoints_finite.fintype
  let A := Finset.univ.filter fun p : V => 0 < width P K p.1
  let Z := Finset.univ.filter fun p : V => ¬ 0 < width P K p.1
  have hcard : A.card + Z.card = Fintype.card V := by
    simpa [A,Z] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (fun p => 0 < width P K p.1)
  have hZ : {p ∈ V | ¬ 0 < width P K p} = Subtype.val '' (↑Z : Set V) := by
    ext p
    constructor
    · rintro ⟨hp, hz⟩
      exact ⟨⟨p,hp⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.2,(Finset.mem_filter.mp hq).2⟩
  choose a ha y hy hself hface using fun p : V => exists_vertex_inward_lift hn P hP hK hB hpoly p.2
  let d : V → Euc n := fun p => P (y p - a p)
  have mem (p : V) (hp : 0 < width P K p.1) : d p ∈ A.image d :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  have hcov : illuminationNumber K ≤ Z.card + 2 * (A.image d).card := by
    refine lift_line P hP hK Z (A.image d)
      (fun p hp => collapsed_light P hP hK p.2 (Finset.mem_filter.mp hp).2)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩) ?_ ?_
    · intro p hp
      have h : 0 < width P K p.1 := by
        by_contra hw
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)
      exact ⟨d p, mem p h, hself p⟩
    · intro x hx
      obtain ⟨p,q,hedge,hp,hq⟩ := exists_edge_in_minExposedFace hB hpoly hx.1 hx.2
      rcases hind p q hedge with h | h
      · exact ⟨d p, mem p h, hface p x hx.1 hp⟩
      · exact ⟨d q, mem q h, hface q x hx.1 hq⟩
  change illuminationNumber K + {p ∈ V | ¬ 0 < width P K p}.ncard ≤ 2 * V.ncard
  rw [hZ, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hle : (A.image d).card ≤ A.card := Finset.card_image_le
  omega

/-- Equality when the collapsed vertex fibers form an independent set.
This includes the case of positive lengths at all vertices. -/
theorem independent_rigidity (hn : 1 ≤ n) (hP : Function.Surjective P)
    (hK : IsConvexBody K) (hq : IsCombinatorialCube (P '' K) ∨ IsAffineBinaryPolytope (P '' K))
    (hind : ∀ p q : vertSet (P '' K), (polytopeGraph (P '' K)).Adj p q →
       0 < width P K p.1 ∨ 0 < width P K q.1) :
    Sharp K := by
  have hB := hq.elim (fun hc => hc.1) (fun hb => hb.1)
  have hpoly := hq.elim (fun hc => hc.2.1) (fun hb => hb.2.1)
  have hv := base_count hn hq
  obtain ⟨hbound,hweak,_,hback⟩ := line_projections hn P hP hK hq
  refine ⟨hweak, ?_, hback⟩
  intro heq
  have hz := independent_zeros hn hP hK hB hpoly hind
  have hpow := pow_succ (2 : ℕ) n
  have hpos (p) (hp : p ∈ vertSet (P '' K)) : 0 < width P K p := by
    by_contra h
    have hne : {p ∈ vertSet (P '' K) | ¬ 0 < width P K p}.Nonempty := ⟨p,hp,h⟩
    have hcard : 0 < {q ∈ vertSet (P '' K) | ¬ 0 < width P K q}.ncard := (Set.ncard_pos (hpoly.extremePoints_finite.subset
      (Set.sep_subset _ _))).mpr hne
    omega
  have hmax (p) (hp : p ∈ vertSet (P '' K)) : ¬ short P K p := by
    intro hs
    have hfin : (intermediate P K).Finite := hpoly.extremePoints_finite.subset (fun _ h => h.1)
    have hs' : 0 < shortCount P K := (Set.ncard_pos hfin).mpr ⟨p,hp,hpos p hp,hs⟩
    omega
  obtain ⟨ι⟩ := ker_frame P hP
  have hprod := product_rigidity hn le_rfl P hP ι hK hB hpoly
    (fun p hp => column_box hP hK ι hp.1 (hpos p hp))
    (fun p hp _ hx _ hy hne => maximal_incompatible hP hK hp.1 (hmax p hp) hx hy hne)
  exact ((illuminationNumber_le_of_isAffineProductWithBox hn le_rfl hB hpoly hprod).2.2 hv).2.mp heq

end Projection
