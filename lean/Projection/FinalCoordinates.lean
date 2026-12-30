-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Deletion
public import Projection.Towers
public import Projection.ChooseMask
public import Projection.TerminalMask
public import Projection.FullBits
public import Projection.Reorder
public import Projection.ReindexHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {n d : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}

theorem final_lists {Q : Set (Euc n)}
    (hB : IsConvexBody B) (hull : B = convexHull ℝ (bits '' (V : Set (Corner n))))
    (φ : Euc n ≃ᵃ[ℝ] Euc n) (hφ : Q = φ '' B)
    {I : Corner n} (hfinal : finalCoordinates V I) (f : Fin d ↪ Fin n)
    (hf : Set.range f = (I : Set (Fin n))) :
    2 ≤ d ∧ (missing (V.image (restrictBits f))).Nonempty ∧
    IndependentMissing (V.image (restrictBits f)) ∧
    IsPolytope Q ∧ ∃ b, HasTwoListBaseCover Q b ∧
      2 * (vertSet Q).ncard + b + 2^(n-d) * (missing (V.image (restrictBits f))).card ≤
        2 * 2^n := by
  obtain ⟨hne,hbit⟩ := all_bits hB hull
  have hcard := mask_two hne hbit hfinal.1
  have hd : 2 ≤ d := by
    have he : I.card = d := by
      rw [← Set.ncard_coe_finset,← hf,Set.ncard_range_of_injective f.injective]
      simp
    omega
  obtain ⟨hm,hi⟩ := mask_independent hfinal f hf
  refine ⟨hd,hm,hi,?_⟩
  have hdn : d ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hdn
  obtain ⟨e,he⟩ := extend_retained f
  obtain ⟨L,hL⟩ := relabel_bits e V
  let W := V.image (fun A => A.map e.symm.toEmbedding)
  have hc : L '' B = convexHull ℝ (bits '' (↑W : Set (Corner (d+k)))) := by
    rw [hull]; exact hL
  have hproj : Q = (L.symm.trans φ) '' (L '' B) := by
    rw [hφ]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨L y,Set.mem_image_of_mem _ hy,by simp⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,by simp⟩
  have hrestr : W.image (retainBits d k) = V.image (restrictBits f) := ordered_corners f e he
  have hi' : IndependentMissing (W.image (retainBits d k)) := by rwa [hrestr]
  have h := deletion_lists (by omega : 1 ≤ d) k (hB.affine_image L) hc _ hproj hi'
  rw [hrestr] at h
  simpa only [Nat.add_sub_cancel_left] using h

/-- The deletion bound holds for any order in which coordinates are
dropped. The embedding enumerates the surviving coordinates. -/
theorem final_coordinates (P : Euc (n+1) →ₗ[ℝ] Euc n)
    (hP : Function.Surjective P) {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (hB : IsConvexBody B) (hull : B = convexHull ℝ (bits '' (V : Set (Corner n))))
    (φ : Euc n ≃ᵃ[ℝ] Euc n) (hφ : P '' K = φ '' B)
    {I : Corner n} (hfinal : finalCoordinates V I) (f : Fin d ↪ Fin n)
    (hf : Set.range f = (I : Set (Fin n))) :
    2 ≤ d ∧ (missing (V.image (restrictBits f))).Nonempty ∧
    IndependentMissing (V.image (restrictBits f)) ∧
    illuminationNumber K + 2^(n-d) * (missing (V.image (restrictBits f))).card +
      (shortCount P K + 1) / 2 ≤ 2^(n+1) := by
  obtain ⟨hd,hm,hi,hq,b,hl,hcost⟩ := final_lists hB hull φ hφ hfinal f hf
  refine ⟨hd,hm,hi,?_⟩
  have hbound := lift_two_lists P hP hK hq hl
  rw [pow_succ]
  omega

/-- A proper binary factor admits a strictly positive initial slack. -/
theorem proper_factor {Q : Set (Euc n)}
    (hB : IsConvexBody B) (hull : B = convexHull ℝ (bits '' (V : Set (Corner n))))
    (φ : Euc n ≃ᵃ[ℝ] Euc n) (hφ : Q = φ '' B)
    (hm : (missing V).Nonempty) : ∃ b, Tower Q b (0 < slack Q b) ∧ 0 < slack Q b := by
  obtain ⟨I,hI⟩ := minimum_mask hm
  let f : Fin I.card ↪ Fin n :=
    ⟨fun i => (I.equivFin.symm i).1,Subtype.val_injective.comp I.equivFin.symm.injective⟩
  have hf : Set.range f = (I : Set (Fin n)) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩; exact (I.equivFin.symm j).2
    · intro hi
      exact ⟨I.equivFin ⟨i,hi⟩, by simp [f]⟩
  obtain ⟨_,hne,_,_,b,hl,hcost⟩ := final_lists hB hull φ hφ hI f hf
  have hpos : 0 < 2^(n-I.card) * (missing (V.image (restrictBits f))).card :=
    Nat.mul_pos (by positivity) (Finset.card_pos.mpr hne)
  have hslack : 0 < slack Q b := by
    have hle : 2 * (vertSet Q).ncard + b < 2 * 2^n := by omega
    unfold slack
    zify at hle
    omega
  exact ⟨b,.lists hl hslack.le,hslack⟩

/-- Strict illumination for every proper binary projection. -/
theorem proper_binary (P : Euc (n+1) →ₗ[ℝ] Euc n)
    (hP : Function.Surjective P) {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (hB : IsConvexBody B) (hull : B = convexHull ℝ (bits '' (V : Set (Corner n))))
    (φ : Euc n ≃ᵃ[ℝ] Euc n) (hφ : P '' K = φ '' B)
    (hm : (missing V).Nonempty) : illuminationNumber K < 2^(n+1) ∧ ¬ IsParallelotope K := by
  obtain ⟨I,hI⟩ := minimum_mask hm
  let f : Fin I.card ↪ Fin n :=
    ⟨fun i => (I.equivFin.symm i).1,Subtype.val_injective.comp I.equivFin.symm.injective⟩
  have hf : Set.range f = (I : Set (Fin n)) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩; exact (I.equivFin.symm j).2
    · intro hi
      exact ⟨I.equivFin ⟨i,hi⟩, by simp [f]⟩
  obtain ⟨_,hne,_,hs⟩ := final_coordinates P hP hK hB hull φ hφ hI f hf
  have hpos : 0 < 2^(n-I.card) * (missing (V.image (restrictBits f))).card :=
    Nat.mul_pos (by positivity) (Finset.card_pos.mpr hne)
  have hlt : illuminationNumber K < 2^(n+1) := by omega
  exact ⟨hlt,fun hb => hlt.ne (IsParallelotope.illuminationNumber (by omega) hb)⟩

end Projection
