-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.IntervalHull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open HadwigerChromatic

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n}
    {Q : Set (Euc (n+1))} {B : Set (Euc n)}

theorem half_in_face (hB : IsConvexBody B) {x y : Euc n}
    (hx : x ∈ B) (hy : y ∈ B) :
    half x y ∈ B ∧ x ∈ minExposedFace B (half x y) ∧ y ∈ minExposedFace B (half x y) := by
  have hxy : half x y ∈ B := by
    rw [half, smul_add]
    apply hB.convex hx hy <;> norm_num
  have hboth : ∀ F : Set (Euc n), IsExposedFace B F →
      half x y ∈ F → x ∈ F ∧ y ∈ F := by
    rintro F ⟨_, f, rfl⟩ hm
    have hmax : ∀ z ∈ B, f z ≤ f (half x y) := hm.2
    have he : f (half x y) = (1 / 2 : ℝ) * (f x + f y) := by
      rw [half, map_smul, map_add, smul_eq_mul]
    refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
    · intro z hz
      linarith only [hmax z hz, hmax y hy, he]
    · intro z hz
      linarith only [hmax z hz, hmax x hx, he]
  refine ⟨hxy, ?_, ?_⟩
  · rw [minExposedFace, Set.mem_sInter]
    intro F hF
    exact (hboth F hF.1 hF.2).1
  · rw [minExposedFace, Set.mem_sInter]
    intro F hF
    exact (hboth F hF.1 hF.2).2

private lemma frontier_of_supporting_form (hB : IsConvexBody B)
    {z : Euc n} {N : Euc n →ₗ[ℝ] ℝ} (hN : IsOutwardNormal B z N) :
    z ∈ frontier B := by
  rw [hB.frontier_eq_sdiff]
  refine ⟨hN.1, ?_⟩
  intro hi
  have hle (v : Euc n) : N v ≤ 0 := by
    by_contra! hv
    have hv0 : v ≠ 0 := by
      intro he
      rw [he, map_zero] at hv
      exact lt_irrefl _ hv
    obtain ⟨_, t, ht, hmem⟩ := illuminates_of_mem_interior hv0 hi
    have h := hN.2.2 _ (interior_subset hmem)
    rw [map_add, map_smul, smul_eq_mul] at h
    linarith only [h, mul_pos ht hv]
  apply hN.2.1
  refine LinearMap.ext fun w => ?_
  change N w = 0
  have hn := hle (-w)
  rw [map_neg] at hn
  linarith only [hle w, hn]

theorem half_light (hB : IsConvexBody B) {x u : Euc n}
    (hx : x ∈ B) (p q : vertSet B) (hp : p.val ∈ minExposedFace B x)
    (hq : q.val ∈ minExposedFace B x) (hl : Illuminates B u (half p.val q.val)) :
    Illuminates B u x := by
  by_cases hi : x ∈ interior B
  · exact illuminates_of_mem_interior hl.1 hi
  have hxf : x ∈ frontier B := by
    rw [hB.frontier_eq_sdiff]
    exact ⟨hx, hi⟩
  apply (illuminates_iff_forall_outwardNormal_neg hB hxf hl.1).mpr
  intro N hN
  have hface : ∀ z ∈ minExposedFace B x, z ∈ B ∧ N x ≤ N z := by
    intro z hz
    let F : Set (Euc n) := {w ∈ B | ∀ y ∈ B, N y ≤ N w}
    have hF : IsExposedFace B F := by
      exact ⟨fun _ hw => hw.1, N, rfl⟩
    have hxF : x ∈ F := ⟨hx, hN.2.2⟩
    rw [minExposedFace, Set.mem_sInter] at hz
    have hzF : z ∈ F := hz F ⟨hF, hxF⟩
    exact ⟨hzF.1, hzF.2 x hx⟩
  obtain ⟨hpB, hNp⟩ := hface _ hp
  obtain ⟨hqB, hNq⟩ := hface _ hq
  have hNm : IsOutwardNormal B (half p.val q.val) N := by
    refine ⟨(half_in_face hB hpB hqB).1, hN.2.1, ?_⟩
    intro y hy
    rw [half, map_smul, map_add, smul_eq_mul]
    linarith only [hN.2.2 y hy, hNp, hNq]
  have hmf := frontier_of_supporting_form hB hNm
  exact (illuminates_iff_forall_outwardNormal_neg hB hmf hl.1).mp hl N hNm

end Projection
