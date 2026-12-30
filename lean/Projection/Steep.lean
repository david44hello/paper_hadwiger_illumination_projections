-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/-- For a line projection, steep pairs suffice away from any fixed lights
if the base is served there and the missed extreme points have a vertical sign. -/
theorem steep_pairs {n : ℕ} (P : Euc (n+1) →ₗ[ℝ] Euc n) (hP : Function.Surjective P)
    {K : Set (Euc (n+1))} (hK : IsConvexBody K)
    (F : Finset (Euc (n+1))) (H : Finset (Euc n))
    (hbase : ∀ z ∈ frontier K, (∀ w ∈ F, ¬ Illuminates K w z) →
      ∃ h ∈ H, Illuminates (P '' K) h (P z))
    {v : LinearMap.ker P} (hv : ‖v‖ = 1)
    (hvertical : ∀ z ∈ K.extremePoints ℝ, (∀ w ∈ F, ¬ Illuminates K w z) →
      ∃ d ∈ ({v, -v} : Finset (LinearMap.ker P)),
        ∀ u ∈ restrictedNormals P K z, inner ℝ u d ≤ -1) :
    illuminationNumber K ≤ F.card + 2 * H.card := by
  have honto : ∀ x, ∃ y, P y = x := hP
  choose lift hlift using honto
  let D : Finset (LinearMap.ker P) := {v, -v}
  let U (t : ℝ) : Finset (Euc (n+1)) :=
    F ∪ (H ×ˢ D).image fun x => (x.2 : Euc (n+1)) + t • lift x.1
  have cardU (t : ℝ) : (U t).card ≤ F.card + 2 * H.card := by
    have hd : D.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    apply Finset.card_image_le.trans
    rw [Finset.card_product, Nat.mul_comm H.card]
    exact Nat.mul_le_mul_right _ hd
  suffices ∃ t, IlluminatesSet K (U t) (K.extremePoints ℝ) by
    obtain ⟨t, ht⟩ := this
    exact (illuminationNumber_le_of_illuminates_extremePoints hK ht).trans (cardU t)
  by_contra bad
  have missed (j : ℕ) : ∃ z ∈ K.extremePoints ℝ,
      ∀ w ∈ U (1/((j : ℝ)+1)), ¬ Illuminates K w z := by
    have h : ¬ IlluminatesSet K (U (1/((j : ℝ)+1))) (K.extremePoints ℝ) :=
      fun h => bad ⟨_, h⟩
    unfold IlluminatesSet at h
    push Not at h
    exact h
  choose z hz hm using missed
  have hF (j : ℕ) : ∀ w ∈ F, ¬ Illuminates K w (z j) :=
    fun w hw => hm j w (Finset.mem_union_left _ hw)
  have hzfr : ∀ j, z j ∈ frontier K := fun j => hK.extremePoints_subset_frontier (hz j)
  have compact : IsCompact (frontier K) :=
    hK.isCompact.of_isClosed_subset isClosed_frontier hK.frontier_subset
  obtain ⟨x, hx, φ, hφ, hlim⟩ := compact.tendsto_subseq hzfr
  have hxF : ∀ w ∈ F, ¬ Illuminates K w x := by
    intro w hw hwx
    obtain ⟨k, hk⟩ := (hlim.eventually ((isOpen_illuminated_points K w).mem_nhds hwx)).exists
    exact hF (φ k) w hw hk
  obtain ⟨h, hh, hserves⟩ := hbase x hx hxF
  choose d hd hmargin using fun j => hvertical (z (φ j)) (hz (φ j)) (hF (φ j))
  have hunit (j) : ‖d j‖ = 1 := by
    rcases Finset.mem_insert.mp (hd j) with hj | hj
    · rw [hj, hv]
    · rw [Finset.mem_singleton.mp hj, norm_neg, hv]
  have hs : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have he := inward_tilt_limit_test P hP hK (fun j => hzfr (φ j)) hlim
    hserves (hlift h) hunit (show (0 : ℝ) < 1 by norm_num) (Eventually.of_forall hmargin)
    (fun j => show (0 : ℝ) < 1 / ((φ j : ℝ) + 1) by positivity) hs
  obtain ⟨k, hk⟩ := he.exists
  exact hm (φ k) _ (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(h, d k), Finset.mem_product.mpr ⟨hh, hd k⟩, rfl⟩)) hk

end Projection
