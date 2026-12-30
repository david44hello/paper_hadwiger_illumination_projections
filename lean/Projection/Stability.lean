-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

open Metric
variable {d : ℕ} {K L : Set (Euc d)}

/-- Rescaling one of two nearby bodies into the other. The target contains
the unit ball, as in the normalized sequence in the stability argument. -/
theorem shrink_into (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hball : closedBall (0 : Euc d) 1 ⊆ L)
    {δ : ℝ} (hδ : 0 < δ) (h : hausdorffDist K L < δ) {x : Euc d} (hx : x ∈ K) :
    (1+δ)⁻¹ • x ∈ L := by
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    hK.nonempty hL.nonempty hK.isCompact.isBounded hL.isCompact.isBounded
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx h hfin
  have hz : δ⁻¹ • (x-y) ∈ L := by
    apply hball
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, div_le_one hδ]
    rw [← dist_eq_norm]
    exact hxy.le
  have ha : (1+δ)⁻¹ + ((1+δ)⁻¹ * δ) = 1 := by field_simp
  have hw := hL.convex hy hz (by positivity) (by positivity) ha
  rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one, ← smul_add, add_sub_cancel] at hw

/-- A single finite family of directions continues to work throughout
a Hausdorff neighborhood among bodies containing the unit ball. -/
theorem stable_list (hK : IsConvexBody K) (hd : 0 < d)
    (hk : closedBall (0 : Euc d) 1 ⊆ K) {U : Finset (Euc d)}
    (hl : IlluminatesSet K U (frontier K)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set (Euc d), IsConvexBody L →
      closedBall (0 : Euc d) 1 ⊆ L → hausdorffDist K L < δ → IlluminatesSet L U L := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hall : IlluminatesSet K U K :=
    illuminates_of_illuminates_extremePoints hK (fun x hx => hl x (hK.extremePoints_subset_frontier hx))
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, ∃ u ∈ U, Illuminates K u ((1+t)^2 • x) := by
    apply hK.isCompact.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨u, hu, hux⟩ := hall x hx
    have hc : Continuous (fun p : ℝ × Euc d => (1+p.1)^2 • p.2) := by fun_prop
    have h0 : (1+(0:ℝ))^2 • x ∈ {z | Illuminates K u z} := by simp [hux]
    filter_upwards [(hc.tendsto (0,x)).eventually
      ((isOpen_illuminated_points K u).mem_nhds h0)] with p hp
    exact ⟨u, hu, hp⟩
  obtain ⟨δ,hd',hδ⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds hev)).exists
  refine ⟨δ, hd', ?_⟩
  intro L hL hball hdist x hx
  have hp : 0 < 1 + δ := by linarith
  have hxK := shrink_into hL hK hk hd' (by rwa [hausdorffDist_comm]) hx
  obtain ⟨u, hu, hne, s, hs, hxs⟩ := hδ _ hxK
  rw [smul_smul, sq, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one] at hxs
  refine ⟨u,hu,hne,(1+δ)⁻¹ * s,by positivity,?_⟩
  have hsubset : (fun z : Euc d => (1+δ) • z) ⁻¹' interior K ⊆ L := by
    intro z hz
    have hw := shrink_into hK hL hball hd' hdist (interior_subset (show (1+δ) • z ∈ interior K from hz))
    rwa [inv_smul_smul₀ hp.ne'] at hw
  apply interior_maximal hsubset (isOpen_interior.preimage (by fun_prop))
  change (1+δ) • (x + ((1+δ)⁻¹ * s) • u) ∈ interior K
  rwa [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem upper_semicontinuous (hK : IsConvexBody K) (hd : 0 < d)
    (hk : closedBall (0 : Euc d) 1 ⊆ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set (Euc d), IsConvexBody L →
      closedBall (0 : Euc d) 1 ⊆ L → hausdorffDist K L < δ →
      illuminationNumber L ≤ illuminationNumber K := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨U,hc,hl⟩ := exists_minLights_attained hK hK.frontier_subset
  obtain ⟨δ,hδ,h⟩ := stable_list hK hd hk hl
  refine ⟨δ,hδ,fun L hL hb he => ?_⟩
  have hfront : IlluminatesSet L U (frontier L) :=
    fun x hx => h L hL hb he x (hL.frontier_subset hx)
  exact (minLights_le_of_illuminatesSet hfront).trans hc.le

end Projection
