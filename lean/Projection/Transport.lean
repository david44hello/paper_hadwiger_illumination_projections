-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Setup
public import HadwigerChromatic.Core.Parallelotope

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

/- Fiber coordinate changes in arbitrary dimension, adapted from the
three-dimensional construction in the chromatic-number paper. -/
lemma transport_orthantTransversal {n kdim : ℕ}
    (π : Euc (n + kdim) →ₗ[ℝ] Euc n)
    (ι : Euc kdim ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + kdim))} {p : Euc n}
    (hort : HasFiberOrthantTransversal π K p) :
    ∃ f : Fin kdim → (Euc kdim →ₗ[ℝ] ℝ), HasFiberOrthantTransversalWith π K p ι f := by
  obtain ⟨ι_p, f_p, z₀, hz₀, hf_ind, hbody, htrans⟩ := hort
  let U : Euc kdim ≃ₗᵢ[ℝ] Euc kdim := ι.trans ι_p.symm
  let f' : Fin kdim → (Euc kdim →ₗ[ℝ] ℝ) := fun i => (f_p i).comp U.toLinearMap
  have hpre : ι ⁻¹' fiberInKer π K z₀ = U.symm '' (ι_p ⁻¹' fiberInKer π K z₀) := by
    ext v; simp only [Set.mem_preimage, Set.mem_image, U]
    constructor
    · intro hv; exact ⟨ι_p.symm (ι v), by simpa using hv, by simp⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  refine ⟨f', z₀, hz₀, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin kdim, g i • f_p i = 0 := by
      ext v
      have := congrArg (fun φ : Euc kdim →ₗ[ℝ] ℝ => φ (U.symm v)) hg
      simpa [f', U] using this
    exact Fintype.linearIndependent_iff.mp hf_ind g hg'
  · rw [hpre]
    exact hbody.affine_image U.symm.toLinearEquiv.toAffineEquiv
  · intro L hL
    let L' : (Fin kdim → Bool) → Euc kdim := fun σ => U (L σ)
    have hL' : IsOrthantTransversal f_p L' := fun σ => by
      refine ⟨by rw [U.norm_map]; exact (hL σ).1, fun i => ?_⟩
      simpa [L', f'] using (hL σ).2 i
    have hill' := htrans L' hL'
    have hfr : frontier (ι ⁻¹' fiberInKer π K z₀) =
        U.symm '' frontier (ι_p ⁻¹' fiberInKer π K z₀) := by
      rw [hpre]
      exact ((affineEquivHomeo U.symm.toLinearEquiv.toAffineEquiv).image_frontier _).symm
    have hint : interior (ι ⁻¹' fiberInKer π K z₀) =
        U.symm '' interior (ι_p ⁻¹' fiberInKer π K z₀) := by
      rw [hpre]
      exact ((affineEquivHomeo U.symm.toLinearEquiv.toAffineEquiv).image_interior _).symm
    intro x hx
    rw [hfr] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨u', hu', hu'_ne, t, ht, hwt⟩ := hill' w hw
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hu'
    refine ⟨L σ, Finset.mem_image_of_mem L (Finset.mem_univ σ), ?_, t, ht, ?_⟩
    · intro h0; apply hu'_ne; simp [L', h0]
    · rw [hint]
      refine ⟨w + t • L' σ, hwt, ?_⟩
      simp [L', map_add, map_smul]

lemma relIlluminates_of_illuminates_fiberInKer {n kdim : ℕ}
    (π : Euc (n + kdim) →ₗ[ℝ] Euc n)
    (ι : Euc kdim ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + kdim))} {p : Euc n} {z₀ z : Euc (n + kdim)}
    (hz₀ : z₀ ∈ fiber π K p) (hz : z ∈ fiber π K p)
    (hbody : IsConvexBody (ι ⁻¹' fiberInKer π K z₀))
    {d : Euc kdim}
    (hill : Illuminates (ι ⁻¹' fiberInKer π K z₀) d
      (ι.symm ⟨z - z₀, by rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]⟩)) :
    RelIlluminates (fiber π K p) (ι d).1 z := by
  let x : Euc kdim := ι.symm ⟨z - z₀, by rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]⟩
  obtain ⟨hd_ne, t, ht, hxt⟩ := hill
  have hker_ne : (ι d).1 ≠ 0 := fun h0 => hd_ne (ι.injective (Subtype.ext (by simpa using h0)))
  refine ⟨hker_ne, t, ht, ?_⟩
  have hfib_eq : fiber π K p = (fun v : Euc kdim => z₀ + (ι v).1) '' (ι ⁻¹' fiberInKer π K z₀) := by
    ext q
    constructor
    · intro hq
      have hkq : q - z₀ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hq.2, hz₀.2, sub_self]
      refine ⟨ι.symm ⟨q - z₀, hkq⟩, ?_, ?_⟩
      · change z₀ + (ι (ι.symm ⟨q - z₀, hkq⟩)).1 ∈ K
        simp [hq.1]
      · simp
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, by change π (z₀ + (ι v).1) = p; rw [map_add, hz₀.2, LinearMap.mem_ker.mp (ι v).2, add_zero]⟩
  have hspan : affineSpan ℝ (fiber π K p) =
      AffineSubspace.mk' z₀ (LinearMap.ker π) := by
    apply le_antisymm
    · rw [affineSpan_le]
      intro q hq
      change q -ᵥ z₀ ∈ LinearMap.ker π
      rw [vsub_eq_sub, LinearMap.mem_ker, map_sub, hq.2, hz₀.2, sub_self]
    · intro q hq
      change q -ᵥ z₀ ∈ LinearMap.ker π at hq
      rw [vsub_eq_sub] at hq
      let v : Euc kdim := ι.symm ⟨q - z₀, hq⟩
      obtain ⟨v₀, hv₀⟩ := hbody.interior_nonempty
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hv₀
      obtain ⟨r₀, hr₀, hball₀⟩ := hv₀
      have hv₀_fib : z₀ + (ι v₀).1 ∈ fiber π K p :=
        ⟨hball₀ (Metric.mem_ball_self hr₀),
          by change π (z₀ + (ι v₀).1) = p; rw [map_add, hz₀.2, LinearMap.mem_ker.mp (ι v₀).2, add_zero]⟩
      by_cases hveq : v = v₀
      · have hqv : q = z₀ + (ι v₀).1 := by
          have : (ι v).1 = q - z₀ := by simp [v]
          rw [← hveq, this, add_sub_cancel]
        rw [hqv]; exact subset_affineSpan ℝ _ hv₀_fib
      · have hpos : 0 < ‖v - v₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hveq)
        let s : ℝ := r₀ / (2 * ‖v - v₀‖)
        have hs : 0 < s := by positivity
        let w : Euc kdim := v₀ + s • (v - v₀)
        have hw_fib : z₀ + (ι w).1 ∈ fiber π K p := by
          refine ⟨hball₀ ?_,
            by change π (z₀ + (ι w).1) = p; rw [map_add, hz₀.2, LinearMap.mem_ker.mp (ι w).2, add_zero]⟩
          rw [Metric.mem_ball, dist_eq_norm]
          simp only [w, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
          have : s * ‖v - v₀‖ = r₀ / 2 := by dsimp [s]; field_simp [hpos.ne']
          linarith
        have hcomb : q = s⁻¹ • ((z₀ + (ι w).1) -ᵥ (z₀ + (ι v₀).1)) +ᵥ (z₀ + (ι v₀).1) := by
          have hv1 : (ι v).1 = q - z₀ := by simp [v]
          simp only [w, map_add, map_smul, map_sub, Submodule.coe_add, Submodule.coe_smul,
            Submodule.coe_sub, vsub_eq_sub, vadd_eq_add, hv1]
          have hsub : z₀ + ((ι v₀).1 + s • (q - z₀ - (ι v₀).1)) - (z₀ + (ι v₀).1) =
              s • (q - z₀ - (ι v₀).1) := by abel
          rw [hsub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]; abel
        rw [hcomb]
        exact AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (fiber π K p)) s⁻¹
          (subset_affineSpan ℝ _ hw_fib) (subset_affineSpan ℝ _ hv₀_fib)
          (subset_affineSpan ℝ _ hv₀_fib)
  have hzt_eq : z + t • (ι d).1 = z₀ + (ι (x + t • d)).1 := by
    have hx : z₀ + (ι x).1 = z := by simp [x]
    rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, ← add_assoc, hx]
  have hzt_span : z + t • (ι d).1 ∈ affineSpan ℝ (fiber π K p) := by
    rw [hspan]
    change (z + t • (ι d).1) -ᵥ z₀ ∈ LinearMap.ker π
    rw [vsub_eq_sub, hzt_eq, add_sub_cancel_left]
    exact (ι (x + t • d)).2
  refine ⟨⟨z + t • (ι d).1, hzt_span⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds] at hxt ⊢
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hxt
  rw [nhds_induced]
  refine ⟨Metric.ball (z + t • (ι d).1) r, Metric.ball_mem_nhds _ hr_pos, ?_⟩
  rintro ⟨q, hq_span⟩ hq_ball
  change q ∈ fiber π K p
  have hkq : q - z₀ ∈ LinearMap.ker π := by
    rw [hspan] at hq_span
    simpa [vsub_eq_sub] using hq_span
  let v : Euc kdim := ι.symm ⟨q - z₀, hkq⟩
  have hdist : dist v (x + t • d) < r := by
    have h1 : (ι (v - (x + t • d))).1 = q - (z + t • (ι d).1) := by
      rw [map_sub, Submodule.coe_sub, hzt_eq]
      have hv1 : (ι v).1 = q - z₀ := by simp [v]
      rw [hv1]; abel
    rw [dist_eq_norm, ← ι.norm_map]
    change ‖(ι (v - (x + t • d))).1‖ < r
    rw [h1, ← dist_eq_norm]
    exact Metric.mem_ball.mp hq_ball
  have hv_mem : v ∈ ι ⁻¹' fiberInKer π K z₀ := hball hdist
  rw [hfib_eq]
  refine ⟨v, hv_mem, ?_⟩
  change z₀ + (ι v).1 = q
  have h1 : (ι v).1 = q - z₀ := by simp [v]
  rw [h1, add_sub_cancel]

end Projection
