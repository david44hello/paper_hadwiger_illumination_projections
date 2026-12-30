-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs

public import Projection.ColumnSavings
public import Projection.Rigidity
public import Projection.HamAffine

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic HadwigerChromatic.ThreeDim

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n} {K : Set (Euc (n+1))}

/-- A vertex cover of the graph induced on the zero columns costs one steep pair
per chosen vertex in addition to the individual lights at the zero columns. -/
theorem zero_cover_bound (hn : 1 ≤ n) (hP : Function.Surjective P)
    (hK : IsConvexBody K) (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (C : Finset (vertSet (P '' K)))
    (hind : ∀ p q : vertSet (P '' K), (polytopeGraph (P '' K)).Adj p q →
       0 < width P K p.1 ∨ 0 < width P K q.1 ∨ p ∈ C ∨ q ∈ C) :
    illuminationNumber K + {p ∈ vertSet (P '' K) | ¬ 0 < width P K p}.ncard ≤
      2 * (vertSet (P '' K)).ncard + 2*C.card := by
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
  let W := A ∪ C
  have mem (p : V) (hp : 0 < width P K p.1) : d p ∈ W.image d :=
    Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
  have hcov : illuminationNumber K ≤ Z.card + 2 * (W.image d).card := by
    refine lift_line P hP hK Z (W.image d)
      (fun p hp => collapsed_light P hP hK p.2 (Finset.mem_filter.mp hp).2)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩) ?_ ?_
    · intro p hp
      have h : 0 < width P K p.1 := by
        by_contra hw
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)
      exact ⟨d p, mem p h, hself p⟩
    · intro x hx
      obtain ⟨p,q,hedge,hp,hq⟩ := exists_edge_in_minExposedFace hB hpoly hx.1 hx.2
      rcases hind p q hedge with h | h | h | h
      · exact ⟨d p, mem p h, hface p x hx.1 hp⟩
      · exact ⟨d q, mem q h, hface q x hx.1 hq⟩
      · exact ⟨d p,Finset.mem_image_of_mem _ (Finset.mem_union_right _ h),hface p x hx.1 hp⟩
      · exact ⟨d q,Finset.mem_image_of_mem _ (Finset.mem_union_right _ h),hface q x hx.1 hq⟩
  change illuminationNumber K + {p ∈ V | ¬ 0 < width P K p}.ncard ≤ 2 * V.ncard + 2*C.card
  rw [hZ, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hle : (W.image d).card ≤ A.card + C.card := Finset.card_image_le.trans (Finset.card_union_le A C)
  omega

theorem sharp_sparse (hn : 1 ≤ n) (hP : Function.Surjective P) (hK : IsConvexBody K)
    (hB : IsConvexBody (P '' K)) (hpoly : IsPolytope (P '' K))
    (hv : (vertSet (P '' K)).ncard ≤ 2^n)
    (hbound : illuminationNumber K + (shortCount P K + 1)/2 ≤ 2^(n+1))
    (hz : SparseZeros P K) : Sharp K := by
  refine ⟨by omega, ?_,IsParallelotope.illuminationNumber (by omega)⟩
  intro heq
  have hpos : ∀ p ∈ vertSet (P '' K), 0 < width P K p := by
    rcases hz with h | ⟨C,hc,hedge⟩
    · exact h
    · have h := zero_cover_bound hn hP hK hB hpoly C hedge
      rw [pow_succ] at heq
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

theorem graph_of_box (hn : 1 ≤ n) {B : Set (Euc n)} (hb : IsParallelotope B) :
    (vertSet B).ncard = 2^n ∧
      ∃ color : vertSet B → Bool, ∀ x y, (polytopeGraph B).Adj x y → color x ≠ color y := by
  obtain ⟨φ,rfl⟩ := hb
  obtain ⟨hcard,col,hcol⟩ := cube_graph_data hn (cube_lists hn).1
  constructor
  · rw [affine_vertex_set',Set.ncard_image_of_injective _ φ.injective,hcard]
  · have hex (p : vertSet (φ '' unitCube n)) : ∃ u : vertSet (unitCube n), φ u.val = p.val := by
      obtain ⟨u,hu,hu'⟩ := (Set.ext_iff.mp (affine_vertex_set' φ (unitCube n)) p.val).mp p.2
      exact ⟨⟨_,hu⟩,hu'⟩
    choose f hf using hex
    exact ⟨fun p => col (f p),fun x y h =>
      hcol (f x) (f y) (transported_adj φ rfl (hf x) (hf y) h)⟩

/-- The full upper bound over an interval hull and strictness upon collapse
in the first projection. The equality assertion covers in addition final
zero columns with a vertex cover smaller than half their number. -/
theorem two_step (hn : 1 ≤ n) {Q : Set (Euc (n+1))} {B : Set (Euc n)}
    (H : IntervalHull P Q B) (hb : IsParallelotope B)
    (L : Euc (n+2) →ₗ[ℝ] Euc (n+1)) (hL : Function.Surjective L)
    {A : Set (Euc (n+2))} (hA : IsConvexBody A) (he : L '' A = Q) :
    illuminationNumber A + (shortCount L A + 1)/2 ≤ 2^(n+2) ∧
    (H.singles.Nonempty → illuminationNumber A < 2^(n+2)) ∧
    (IsParallelotope A → illuminationNumber A = 2^(n+2)) ∧
    (SparseZeros L A → Sharp A) := by
  obtain ⟨hcard,col,hcol⟩ := graph_of_box hn hb
  have ht : ProperOnSingles H ∅ col :=
    ⟨Finset.empty_subset _,fun x _ y _ _ _ h => hcol x y h⟩
  obtain ⟨k,hk,hs⟩ := bipartite_columns hn H col hcol col ht
  have hq : IsPolytope (L '' A) := by rw [he]; exact H.poly
  have hcov : HasTwoListBaseCover (L '' A) k := by rw [he]; exact hk
  have hz : slack B 0 = 0 := by simp [slack,hcard]
  have hq' : 0 ≤ slack Q k := by omega
  have hpow : (2:ℤ)^(n+1) = ((2^(n+1):ℕ):ℤ) := by push_cast; rfl
  unfold slack at hq'
  rw [hpow] at hq'
  have h := lift_two_lists L hL hA hq hcov
  rw [he] at h
  have hbound : illuminationNumber A + (shortCount L A + 1)/2 ≤ 2^(n+2) := by
    rw [pow_succ]
    omega
  refine ⟨hbound,?_,IsParallelotope.illuminationNumber (by omega),?_⟩
  · intro hsing
    have := bipartite_saving hn H col hcol hcard.le hsing L hL hA he
    omega
  · exact sharp_sparse (by omega) hL hA (by rw [he]; exact H.source) hq
      (by rw [he]; omega) hbound

theorem sparse_line (hn : 1 ≤ n) (hP : Function.Surjective P)
    (hK : IsConvexBody K) (hq : IsCombinatorialCube (P '' K) ∨ IsAffineBinaryPolytope (P '' K))
    (hz : SparseZeros P K) : Sharp K :=
  sharp_sparse hn hP hK (hq.elim (·.1) (·.1)) (hq.elim (·.2.1) (·.2.1))
    (base_count hn hq) (line_projections hn P hP hK hq).1 hz

end Projection
