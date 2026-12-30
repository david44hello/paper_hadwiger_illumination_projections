-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.PermuteGain
public import Projection.ProperGain
public import Projection.GainOffers
public import Projection.OffersAffine
public import Projection.PairLists
public import Projection.ModelPairs
public import Projection.HullsEquivalent
public import Projection.DoubleSavings
public import Projection.SparseZeros

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

open HadwigerChromatic.ThreeDim

variable {b : ℕ} {V : Finset (Corner n)} {φ : Euc n ≃ᵃ[ℝ] Euc n}

/-- For any parity lists having the midpoint property, apply the group
removal rule. The deletion set need not have minimum cardinality. -/
theorem binary_groups (hn : 1 ≤ n) (H : IntervalHull P Q B)
    {code : vertSet B → Corner n} (m : BinaryModel V φ B code)
    {T : Finset (vertSet B)} {χ : vertSet B → Bool} (ht : ProperOnSingles H T χ)
    {ec : Fin b → Bool} {ed : Fin b → Euc n} (h : ParityOffers V φ B ec ed) :
    HasTwoListBaseCover B b ∧ ∃ k, HasTwoListBaseCover Q k ∧
      2*slack B b - T.card + (groups H.singles T χ (fun x => parity (code x))).card ≤ slack Q k := by
  have hs := offers_pair H.target m h
  exact ⟨lists_of_pair hn H.target H.basePoly hs,interval_groups hn H ht hs⟩

/-- Existence of parity lists with strictly positive slack for every proper
binary hull, including affine copies. -/
theorem proper_offers (hn : 1 ≤ n) (hB : IsConvexBody B)
    (hφ : B = φ '' convexHull ℝ (bits '' (V : Set (Corner n))))
    (hm : (missing V).Nonempty) :
    (∃ code, BinaryModel V φ B code) ∧
      ∃ (b : ℕ) (ec : Fin b → Bool) (ed : Fin b → Euc n),
        ParityOffers V φ B ec ed ∧ 0 < slack B b := by
  let C := convexHull ℝ (bits '' (V : Set (Corner n)))
  have heq : φ.symm '' B = C := by
    rw [hφ]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨φ x,Set.mem_image_of_mem _ hx,φ.symm_apply_apply x⟩
  have hC : IsConvexBody C := heq ▸ hB.affine_image φ.symm
  have hv : vertSet C = bits '' (V : Set (Corner n)) := binary_vertices V
  obtain ⟨e,L,hL,hg⟩ := reordered_gain hC rfl hm
  obtain ⟨k,ec,ed,ho,hs⟩ := offers_of_gain hn hC hv (permute_gain e hv L hL hg)
  constructor
  · apply model_of_vertices
    rw [hφ,affine_vertex_set',binary_vertices,Set.image_image]
  · rw [hφ]
    exact ⟨k,ec,_,offers_affine ho hs φ⟩

/-- The distance-two exclusion and a two-coloring at distance four imply
twice the positive base saving, even with arbitrary first-column collapses. -/
theorem separated_columns (hn : 1 ≤ n) (H : IntervalHull P Q B)
    (hφ : B = φ '' convexHull ℝ (bits '' (V : Set (Corner n))))
    (hm : (missing V).Nonempty) {paint : Corner n → Bool} (hs : SeparatedHoles V paint) :
    ∃ (b : ℕ) (ec : Fin b → Bool) (ed : Fin b → Euc n), ParityOffers V φ B ec ed ∧
      HasTwoListBaseCover B b ∧ 0 < slack B b ∧
      (∃ k, HasTwoListBaseCover Q k ∧ 2 * slack B b ≤ slack Q k) ∧
      ∀ (L : Euc (n+2) →ₗ[ℝ] Euc (n+1)), Function.Surjective L →
        ∀ K, IsConvexBody K → L '' K = Q →
        (illuminationNumber K:ℤ) + 2*slack B b + ((shortCount L K + 1)/2:ℕ) ≤ 2^(n+2) := by
  obtain ⟨⟨code,m⟩,k,ec,ed,ho,hpos⟩ := proper_offers hn H.target hφ hm
  exact ⟨k,ec,ed,ho,lists_of_pair hn H.target H.basePoly (offers_pair H.target m ho),
    hpos,double_slack hn H m hs hφ ho,fun L hL _ hK he =>
      double_saving hn H m hs hφ ho L hL hK he⟩

end Projection
