-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Steep
public import Projection.Collapsed
public import Projection.Direction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- Each horizontal light costs two directions. One fixed light suffices
for each exceptional vertex if it covers its whole fiber. -/
theorem lift_line {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (Z : Finset (vertSet (P '' K))) (H : Finset (Euc n))
    (hf : ∀ p ∈ Z, ∃ w, ∀ z ∈ fiber P K p.1, Illuminates K w z)
    (hzero : ∀ p : vertSet (P '' K), ¬ 0 < width P K p.1 → p ∈ Z)
    (hh : ∀ p : vertSet (P '' K), p ∉ Z → ∃ u ∈ H, Illuminates (P '' K) u p.1)
    (hnv : ∀ x ∈ P '' K \ vertSet (P '' K), ∃ u ∈ H, Illuminates (P '' K) u x) :
    illuminationNumber K ≤ Z.card + 2 * H.card := by
  choose light hl using fun p : ↥Z => hf p.1 p.2
  let F := Z.attach.image light
  have hZ (z : Euc (n+1)) (hz : z ∈ K) (hmiss : ∀ w ∈ F, ¬ Illuminates K w z)
      (hv : P z ∈ vertSet (P '' K)) : (⟨P z, hv⟩ : vertSet (P '' K)) ∉ Z := by
    intro h
    let p : ↥Z := ⟨⟨P z, hv⟩, h⟩
    exact hmiss _ (Finset.mem_image_of_mem light (Finset.mem_attach Z p)) (hl p z ⟨hz, rfl⟩)
  obtain ⟨ι⟩ := ker_frame P hP
  let v := ι (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv : ‖v‖ = 1 := by simp [v]
  have hF : F.card ≤ Z.card := Finset.card_image_le.trans (by simp)
  refine le_trans (steep_pairs P hP hK F H ?_ hv ?_) (Nat.add_le_add_right hF _)
  · intro z hz hm
    by_cases h : P z ∈ vertSet (P '' K)
    · exact hh ⟨_, h⟩ (hZ z (hK.frontier_subset hz) hm h)
    · exact hnv _ ⟨⟨z, hK.frontier_subset hz, rfl⟩, h⟩
  · intro z hz hm
    apply vertical_sign P hP hK hz.1 _ hv
    by_contra hn
    have h := collapsed_extreme P hP hK hz hn
    exact hZ z hz.1 hm h (hzero ⟨_, h⟩ hn)

theorem count_intermediate {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) 
    {K : Set (Euc (n+1))} 
    [Fintype (vertSet (P '' K))] :
    shortCount P K = (Finset.univ.filter fun p : vertSet (P '' K) =>
      0 < width P K p.1 ∧ short P K p.1).card := by
  let A := Finset.univ.filter fun p : vertSet (P '' K) =>
    0 < width P K p.1 ∧ short P K p.1
  have h : intermediate P K = Subtype.val '' (↑A : Set (vertSet (P '' K))) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, (Finset.mem_filter.mp hp).2⟩
  rw [shortCount, h, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

end Projection
