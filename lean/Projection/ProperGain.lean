-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.FinalCoordinates

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic HadwigerChromatic.ThreeDim
variable {n : ℕ} {V : Finset (Corner n)} {B : Set (Euc n)}

private lemma gain_relabel (e : Equiv.Perm (Fin n)) (V : Finset (Corner n)) :
    ∃ L : Euc n ≃ᵃ[ℝ] Euc n,
      (∀ A : Corner n, L (bits A) = bits (A.map e.symm.toEmbedding)) ∧
      L '' convexHull ℝ (bits '' (V : Set (Corner n))) =
        convexHull ℝ (bits '' (↑(V.image (fun A => A.map e.symm.toEmbedding)) :
          Set (Corner n))) := by
  let T : Euc n ≃ₗ[ℝ] Euc n :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin n => x (e i))
      invFun := fun x => WithLp.toLp 2 (fun i : Fin n => x (e.symm i))
      left_inv := by
        intro x
        ext i
        change x (e (e.symm i)) = x i
        rw [e.apply_symm_apply]
      right_inv := by
        intro x
        ext i
        change x (e.symm (e i)) = x i
        rw [e.symm_apply_apply]
      map_add' := by intros; ext i; rfl
      map_smul' := by intros; ext i; rfl }
  have hbits : ∀ A : Corner n,
      T.toLinearMap (bits A) = bits (A.map e.symm.toEmbedding) := by
    intro A
    ext i
    have hi : i ∈ A.map e.symm.toEmbedding ↔ e i ∈ A := by
      constructor
      · intro h
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp h
        change e.symm j = i at hji
        rw [← hji, e.apply_symm_apply]
        exact hj
      · intro h
        exact Finset.mem_map.mpr ⟨e i, h, e.symm_apply_apply i⟩
    change (if e i ∈ A then (1 : ℝ) else 0) =
      (if i ∈ A.map e.symm.toEmbedding then (1 : ℝ) else 0)
    simp only [hi]
  refine ⟨T.toAffineEquiv, hbits, ?_⟩
  change T.toLinearMap '' convexHull ℝ (bits '' (V : Set (Corner n))) = _
  rw [LinearMap.image_convexHull, Finset.coe_image, Set.image_image, Set.image_image]
  exact congrArg
    (fun g : Corner n → Euc n => convexHull ℝ (g '' (V : Set (Corner n))))
    (funext hbits)

private lemma gain_embedding (hB : IsConvexBody B)
    (hull : B = convexHull ℝ (bits '' (V : Set (Corner n))))
    (hm : (missing V).Nonempty) :
    ∃ (d : ℕ) (f : Fin d ↪ Fin n), 1 ≤ d ∧
      (missing (V.image (restrictBits f))).Nonempty ∧
      IndependentMissing (V.image (restrictBits f)) := by
  obtain ⟨I, hfinal⟩ := minimum_mask hm
  obtain ⟨hne, hvar⟩ := all_bits hB hull
  have hd : 2 ≤ I.card := mask_two hne hvar hfinal.1
  let g : Fin I.card ≃ ↥I :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let f : Fin I.card ↪ Fin n :=
    ⟨fun i => (g i).val, fun i j h => g.injective (Subtype.ext h)⟩
  have hf : Set.range f = (I : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (g i).property
    · intro hx
      obtain ⟨i, hi⟩ := g.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  exact ⟨I.card, f, by omega, mask_independent hfinal f hf⟩

private lemma gain_one_retained {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    {W : Finset (Corner (d+k))} {C : Set (Euc (d+k))}
    (hC : IsConvexBody C)
    (hull : C = convexHull ℝ (bits '' (W : Set (Corner (d+k)))))
    (hm : (missing (W.image (retainBits d k))).Nonempty)
    (hi : IndependentMissing (W.image (retainBits d k))) :
    Gain C 1 := by
  have hp : IsPolytope C := by
    refine ⟨W.image bits, ?_⟩
    rw [Finset.coe_image]
    exact hull
  have hb : BinaryCoordinates C := by
    intro x hx i
    rw [hull, binary_vertices] at hx
    obtain ⟨A, _, rfl⟩ := hx
    change (if i ∈ A then (1 : ℝ) else 0) = 0 ∨
      (if i ∈ A then (1 : ℝ) else 0) = 1
    by_cases h : i ∈ A <;> simp [h]
  have hv : vertSet (retain d k '' C) =
      bits '' (↑(W.image (retainBits d k)) : Set (Corner d)) := by
    rw [hull, retain_hull, binary_vertices]
  obtain ⟨z, a, hcov, hle⟩ := retain_gain hd k hC hp hb hv hi
  have hpos : 0 < 2^k * (missing (W.image (retainBits d k))).card :=
    Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) k) (Finset.card_pos.mpr hm)
  refine ⟨z, a, hcov, ?_⟩
  omega

theorem reordered_gain (hB : IsConvexBody B)
    (hull : B = convexHull ℝ (bits '' (V : Set (Corner n))))
    (hm : (missing V).Nonempty) :
    ∃ (e : Equiv.Perm (Fin n)) (L : Euc n ≃ᵃ[ℝ] Euc n),
      (∀ A : Corner n, L (bits A) = bits (A.map e.symm.toEmbedding)) ∧ Gain (L '' B) 1 := by
  obtain ⟨d, f, hd, hmiss, hi⟩ := gain_embedding hB hull hm
  have hdn : d ≤ n := by
    simpa using Fintype.card_le_of_injective f f.injective
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn
  obtain ⟨e, he⟩ := extend_retained f
  obtain ⟨L, hbits, hL⟩ := gain_relabel e V
  let W := V.image (fun A => A.map e.symm.toEmbedding)
  have hW : W.image (retainBits d k) = V.image (restrictBits f) :=
    ordered_corners (V := V) f e he
  have hull' : L '' B = convexHull ℝ (bits '' (W : Set (Corner (d+k)))) := by
    rw [hull]
    exact hL
  rw [← hW] at hmiss hi
  exact ⟨e, L, hbits, gain_one_retained hd k (hB.affine_image L) hull' hmiss hi⟩

end Projection
