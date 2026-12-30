-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Sparse
public import Projection.Downward

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic.ThreeDim

private lemma direction_serves_face' {n : ℕ}
    {B : Set (Euc n)} (hB : IsConvexBody B)
    {p x u : Euc n} (hp : p ∈ frontier B) (hx : x ∈ B)
    (hface : p ∈ minExposedFace B x) (hu : Illuminates B u p) :
    Illuminates B u x := by
  by_cases hi : x ∈ interior B
  · exact illuminates_of_mem_interior hu.1 hi
  have hfr : x ∈ frontier B := by rw [hB.frontier_eq_sdiff]; exact ⟨hx, hi⟩
  apply (illuminates_iff_forall_outwardNormal_neg hB hfr hu.1).mpr
  intro N hN
  let F := {y ∈ B | ∀ w ∈ B, N w ≤ N y}
  have hF : IsExposedFace B F := ⟨fun _ h => h.1, N, rfl⟩
  have hxF : x ∈ F := ⟨hx, hN.2.2⟩
  have hpF : p ∈ F := Set.mem_sInter.mp hface F ⟨hF, hxF⟩
  exact (illuminates_iff_forall_outwardNormal_neg hB hp hu.1).mp hu N
    ⟨hpF.1, hN.2.1, hpF.2⟩

theorem sparse_lists {n Δ : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}
    (hd : MissingDegree V Δ) (hn : 3*Δ+4 < n)
    (hB : IsConvexBody B) (hp : IsPolytope B)
    (hV : vertSet B = bits '' (V : Set (Corner n))) :
    MarkedTwoColorCover B 0 (missing V).card := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨y, hy⟩ := hB.interior_nonempty
  obtain ⟨u,hu⟩ := exists_ne (0 : Euc n)
  let dir : vertSet B → Euc n := fun p => y - p.1
  have hfr (p : vertSet B) : p.1 ∈ frontier B := hB.extremePoints_subset_frontier p.2
  have hv (p : vertSet B) : Illuminates B (dir p) p.1 := by
    have hne : y ≠ p.1 := by
      intro he
      have h := hfr p
      rw [hB.frontier_eq_sdiff] at h
      exact h.2 (he ▸ hy)
    exact ⟨sub_ne_zero.mpr hne,1,one_pos,by simpa [dir] using hy⟩
  let e := (missing V).equivFin.symm
  let color := fun i => parity (e i).1
  let nonzero := fun w : Corner n => if sparseDirection V y w = 0 then u else sparseDirection V y w
  refine ⟨fun p => binParity p.1, dir, ∅, color, fun i => nonzero (e i).1, by simp, hv, ?_⟩
  intro x hx
  obtain ⟨p, q, hpq, hpf, hqf⟩ := exists_edge_in_minExposedFace hB hp hx.1 hx.2
  right
  intro c
  by_cases hpc : binParity p.1 = c
  · exact Or.inl ⟨p,hpc,direction_serves_face' hB (hfr p) hx.1 hpf (hv p)⟩
  by_cases hqc : binParity q.1 = c
  · exact Or.inl ⟨q,hqc,direction_serves_face' hB (hfr q) hx.1 hqf (hv q)⟩
  obtain ⟨A,hA,hxA⟩ := (show p.1 ∈ bits '' (V : Set (Corner n)) by rw [← hV]; exact p.2)
  obtain ⟨C,hC,hxC⟩ := (show q.1 ∈ bits '' (V : Set (Corner n)) by rw [← hV]; exact q.2)
  have hrigid := edge_rigid hV hpq hxA hxC
  have hne : A ≠ C := fun h => hpq.1 (hxA.symm.trans ((congrArg bits h).trans hxC))
  rw [← hxA,bits_parity] at hpc
  rw [← hxC,bits_parity] at hqc
  have he : parity A = parity C := by
    revert hpc hqc
    cases parity A <;> cases parity C <;> cases c <;> decide
  obtain ⟨w,hw,t,hpar,hs⟩ := pair_witness hrigid hne he
  have hcol : parity w = c := by
    revert hpar hpc
    cases parity w <;> cases parity A <;> cases c <;> decide
  right
  refine ⟨e.symm ⟨w,hw⟩,by simp [color,hcol],?_⟩
  simp only [e.apply_symm_apply]
  change Illuminates B (nonzero w) x
  have hnz : nonzero w ≠ 0 := by dsimp [nonzero]; split_ifs <;> assumption
  by_cases hxi : x ∈ interior B
  · exact illuminates_of_mem_interior hnz hxi
  have hxfr : x ∈ frontier B := by rw [hB.frontier_eq_sdiff]; exact ⟨hx.1,hxi⟩
  apply (illuminates_iff_forall_outwardNormal_neg hB hxfr hnz).mpr
  intro N hN
  let F := {z ∈ B | ∀ v ∈ B, N v ≤ N z}
  have hF : IsExposedFace B F := ⟨fun _ h => h.1,N,rfl⟩
  have hxF : x ∈ F := ⟨hx.1,hN.2.2⟩
  have h₁ : p.1 ∈ F := Set.mem_sInter.mp hpf F ⟨hF,hxF⟩
  have h₂ : q.1 ∈ F := Set.mem_sInter.mp hqf F ⟨hF,hxF⟩
  have hA' : N (bits A) = N x := by
    rw [hxA]
    exact le_antisymm (hxF.2 _ h₁.1) (h₁.2 _ hx.1)
  have hC' : N (bits C) = N x := by
    rw [hxC]
    exact le_antisymm (hxF.2 _ h₂.1) (h₂.2 _ hx.1)
  have hl : N (y - p.1) < 0 :=
    (illuminates_iff_forall_outwardNormal_neg hB (hfr p) (hv p).1).mp (hv p) N
      ⟨p.2.1,hN.2.1,h₁.2⟩
  rw [map_sub] at hl
  have hstrict : N y < N x := (sub_neg.mp hl).trans_le (hxF.2 _ h₁.1)
  have hm : ∀ a ∈ V, N (bits a) ≤ N x := by
    intro a ha
    have ha' : bits a ∈ vertSet B := by rw [hV]; exact ⟨_,ha,rfl⟩
    exact hxF.2 _ ha'.1
  have hneg := sparse_neg hd hn hrigid hw hs N hstrict hm hA' hC'
  have hnon : sparseDirection V y w ≠ 0 := by
    intro he'
    rw [he', map_zero] at hneg
    exact lt_irrefl _ hneg
  simpa [nonzero,hnon] using hneg

/-- Theorem 1.1(b), the sparse-missing-corner refinement. -/
theorem sparse_saving {n Δ : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)} (hn : 3*Δ+4 < n) (P : Euc (n+1) →ₗ[ℝ] Euc n)
    (hP : Function.Surjective P) {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (hd : MissingDegree V Δ) (hB : IsConvexBody B)
    (hull : B = convexHull ℝ (bits '' (V : Set (Corner n))))
    (φ : Euc n ≃ᵃ[ℝ] Euc n) (hφ : P '' K = φ '' B) :
    illuminationNumber K + (missing V).card + (shortCount P K + 1) / 2 ≤ 2^(n+1) := by
  have hv : vertSet B = bits '' (V : Set (Corner n)) := by rw [hull, binary_vertices]
  have hp : IsPolytope B := ⟨V.image bits, by rwa [Finset.coe_image]⟩
  have hq : IsPolytope (P '' K) := by
    obtain ⟨S,hs⟩ := hp
    refine ⟨S.image φ, ?_⟩
    rw [hφ, hs, Finset.coe_image]
    exact AffineMap.image_convexHull φ.toAffineMap _
  have count : (vertSet (P '' K)).ncard = V.card := by
    rw [hφ, affine_vertex_set',hv, Set.ncard_image_of_injective _ φ.injective,
      Set.ncard_image_of_injective _ bits_injective,Set.ncard_coe_finset]
  have hm := sparse_lists hd hn hB hp hv
  obtain ⟨b,hb,hl⟩ := twoList_of_marked (marked_affine φ hm)
  rw [← hφ] at hl
  have hbound := lift_two_lists P hP hK hq hl
  rw [count] at hbound
  have htot : (missing V).card = 2^n - V.card := by
    rw [missing, Finset.card_sdiff_of_subset (Finset.subset_univ V), Finset.card_univ]
    simp [Corner, Fintype.card_finset]
  have hsize : V.card ≤ 2^n := by
    simpa [Corner,Fintype.card_finset] using V.card_le_univ
  rw [pow_succ]
  omega

end Projection
