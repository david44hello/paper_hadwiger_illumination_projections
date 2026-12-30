-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Downset
public import Projection.TwoLists

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic.ThreeDim
variable {n : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}

theorem bits_parity (A : Corner n) : binParity (bits A) = parity A := by
  have h : (Finset.univ.filter fun i => bits A i = 1) = A := by
    ext i; simp [bits]
  simp [binParity,parity,h]

theorem binary_vertices (V : Finset (Corner n)) :
    vertSet (convexHull ℝ (bits '' (V : Set (Corner n)))) = bits '' (V : Set (Corner n)) := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  have hv (A : Corner n) : bits A ∈ (unitCube n).extremePoints ℝ := by
    rw [unitCube_extremePoints_eq]
    exact ⟨fun i => decide (i ∈ A), by ext i; simp [bits,cubeCorner]⟩
  have hb : convexHull ℝ (bits '' (V : Set (Corner n))) ⊆ unitCube n := by
    apply convexHull_min _ (witness_unitCube_isConvexBody n).1.1
    rintro _ ⟨A,_,rfl⟩
    exact (hv A).1
  rintro _ ⟨A,ha,rfl⟩
  exact ⟨subset_convexHull ℝ _ ⟨A,ha,rfl⟩,fun _ hy _ hz h => (hv A).2 (hb hy) (hb hz) h⟩

theorem downset_lists (hn : 1 ≤ n) (hd : Downward V)
    (hB : IsConvexBody B) (hv : vertSet B = bits '' (V : Set (Corner n))) :
    StrongMidpointCover B 0 ((missing V).card + (missing V \ minimalMissing V).card) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,hp⟩ := hB.interior_nonempty
  obtain ⟨u,hu⟩ := exists_ne (0 : Euc n)
  let J := ↥(missing V) ⊕ ↥(missing V \ minimalMissing V)
  let k := (missing V).card + (missing V \ minimalMissing V).card
  have hJ : Fintype.card J = k := by simp only [J,k,Fintype.card_sum,Fintype.card_coe]
  let e : Fin k ≃ J := (Fintype.equivFinOfCardEq hJ).symm
  let color : J → Bool := Sum.elim (fun w => parity w.1) (fun w => !(parity w.1))
  let corner : J → Corner n := Sum.elim Subtype.val Subtype.val
  let dir (j : J) := if bits (corner j) = p then u else p - bits (corner j)
  refine ⟨∅, color ∘ e, dir ∘ e, by simp, ?_⟩
  intro x y hne heq
  obtain ⟨A,hA,hx⟩ := (show x.val ∈ bits '' (V : Set (Corner n)) from hv ▸ x.property)
  obtain ⟨C,hC,hy⟩ := (show y.val ∈ bits '' (V : Set (Corner n)) from hv ▸ y.property)
  rw [← hx, ← hy, bits_parity, bits_parity] at heq
  have ne : A ≠ C := fun h => hne (Subtype.ext (hx.symm.trans ((congrArg bits h).trans hy)))
  have vert (w : Corner n) (hw : w ∈ V) : bits w ∈ vertSet B := by
    rw [hv]; exact ⟨w,hw,rfl⟩
  by_cases hpair : ∃ R ∈ V, ∃ S ∈ V, parity R ≠ parity A ∧ parity S ≠ parity A ∧
        bits R + bits S = bits A + bits C
  · obtain ⟨R,hR,S,hS,h₁,h₂,hs⟩ := hpair
    left
    refine ⟨⟨_,vert R hR⟩,⟨_,vert S hS⟩,?_,?_,?_⟩ <;> simp [← hx, ← hy,bits_parity,h₁,h₂,hs]
  obtain ⟨hint,hw,hm⟩ := downset_pair hd hA hC ne heq hpair
  have ex : ∃ j : J, corner j = A ∪ C ∧ color j = !(parity A) := by
    by_cases h : parity (A ∪ C) = parity A
    · exact ⟨Sum.inr ⟨A ∪ C, Finset.mem_sdiff.mpr ⟨hw, fun h' => hm h' h⟩⟩,
        rfl, congrArg Bool.not h⟩
    · refine ⟨Sum.inl ⟨A ∪ C, hw⟩, rfl, ?_⟩
      change parity (A ∪ C) = !(parity A)
      revert h
      cases parity (A ∪ C) <;> cases parity A <;> decide
  obtain ⟨j,hj,hcol⟩ := ex
  right; right; right
  refine ⟨e.symm j, ?_, ?_⟩
  · rw [Function.comp_apply, e.apply_symm_apply, hcol, ← hx, bits_parity]
  · rw [Function.comp_apply,e.apply_symm_apply,← hx,← hy]
    unfold dir
    rw [hj]
    exact midpoint_light hB hp hu (vert _ hint).1 (bit_balance A C)

/-- The downward-closed refinement in Theorem 1.1(b). Each minimal
missing corner saves one extra direction before the averaging argument. -/
theorem downward_saving (hn : 1 ≤ n) (P : Euc (n+1) →ₗ[ℝ] Euc n)
    (hP : Function.Surjective P) {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (hd : Downward V) (hB : IsConvexBody B)
    (hull : B = convexHull ℝ (bits '' (V : Set (Corner n))))
    (φ : Euc n ≃ᵃ[ℝ] Euc n) (hφ : P '' K = φ '' B) :
    illuminationNumber K + (minimalMissing V).card + (shortCount P K + 1) / 2 ≤ 2^(n+1) := by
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
  have hm := marked_of_strongMidpoint hn hB hp (downset_lists hn hd hB hv)
  obtain ⟨b,hb,hl⟩ := twoList_of_marked (marked_affine φ hm)
  rw [← hφ] at hl
  have hbound := lift_two_lists P hP hK hq hl
  rw [count] at hbound
  have htot : (missing V).card = 2^n - V.card := by
    rw [missing, Finset.card_sdiff_of_subset (Finset.subset_univ V), Finset.card_univ]
    simp [Corner, Fintype.card_finset]
  have hsize : V.card ≤ 2^n := by
    simpa [Corner,Fintype.card_finset] using V.card_le_univ
  have hsub : minimalMissing V ⊆ missing V := Finset.filter_subset _ _
  have hmle := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hsub] at hb
  rw [pow_succ]
  omega

end Projection
