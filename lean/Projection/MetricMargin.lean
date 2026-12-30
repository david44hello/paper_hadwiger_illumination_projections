-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Metric

@[expose] public section
noncomputable section

open Set Filter MeasureTheory HadwigerChromatic
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem real_inner_le_norm_mul_norm {r : ℕ} (x y : Euc r) :
    inner ℝ x y ≤ ‖x‖ * ‖y‖ := by
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm x y)

theorem scale_margin {n r : ℕ} {P : Euc (n+r) →ₗ[ℝ] Euc n}
    (T : Euc r ≃ₗ[ℝ] LinearMap.ker P) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : LinearMap.ker P) (a d : Euc r) (l : ℝ), ‖u‖ = 1 → ‖a‖ = 1 → ‖d‖ = 1 →
        0 < l → (∀ y, inner ℝ u (T y) = l * inner ℝ a y) →
        inner ℝ a d ≤ -c → inner ℝ u (ι (renorm T ι d)) ≤ -δ := by
  let A := T.toContinuousLinearEquiv.toContinuousLinearMap
  let B := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let M := ‖A‖+1
  let N := ‖B‖+1
  have hM : 0 < M := by unfold M; positivity
  have hN : 0 < N := by unfold N; positivity
  refine ⟨c / N / M, by positivity, ?_⟩
  intro u a d l hu ha hd hl hyp hneg
  have h₁ : ‖T.symm u‖ ≤ N := by
    have h := B.le_opNorm u
    rw [hu, mul_one] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have h₂ : ‖T d‖ ≤ M := by
    have h := A.le_opNorm d
    rw [hd, mul_one] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have hp : 0 < ‖T d‖ := by
    rw [norm_pos_iff, map_ne_zero_iff T T.injective]
    exact norm_ne_zero_iff.mp (by rw [hd]; norm_num)
  have h₃ := hyp (T.symm u)
  rw [T.apply_symm_apply, real_inner_self_eq_norm_sq, hu, one_pow] at h₃
  have h₄ : inner ℝ a (T.symm u) ≤ N := by
    refine (real_inner_le_norm_mul_norm _ _).trans ?_
    rwa [ha, one_mul]
  have h₅ : 1 / N ≤ l := (div_le_iff₀ hN).mpr
    (h₃.le.trans (mul_le_mul_of_nonneg_left h₄ hl.le))
  have h₆ : inner ℝ u (T d) ≤ -(c / N) := by
    rw [hyp]
    have h := mul_le_mul_of_nonneg_left hneg hl.le
    rw [div_eq_mul_one_div c N]
    nlinarith [mul_le_mul_of_nonneg_left h₅ hc.le]
  rw [renorm, ι.apply_symm_apply, real_inner_smul_right, inv_mul_eq_div, div_le_iff₀ hp]
  exact h₆.trans (by
    rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hM]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity))


theorem renorm_unit {n r : ℕ} {P : Euc (n+r) →ₗ[ℝ] Euc n}
    (T : Euc r ≃ₗ[ℝ] LinearMap.ker P) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {d : Euc r} (hd : ‖d‖ = 1) :
    ‖renorm T ι d‖ = 1 := by
  have hp : T d ≠ 0 := (map_ne_zero_iff T T.injective).mpr
    (norm_ne_zero_iff.mp (by rw [hd]; norm_num))
  rw [renorm, ι.symm.norm_map, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

theorem renorm_rel {n r : ℕ} {P : Euc (n+r) →ₗ[ℝ] Euc n}
    (T : Euc r ≃ₗ[ℝ] LinearMap.ker P) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) {d : Euc r} (hd : ‖d‖ = 1)
    {F : Set (Euc (n+r))} {z : Euc (n+r)}
    (h : RelIlluminates F (T d) z) : RelIlluminates F (ι (renorm T ι d)) z := by
  have hp : T d ≠ 0 := (map_ne_zero_iff T T.injective).mpr
    (norm_ne_zero_iff.mp (by rw [hd]; norm_num))
  have hn := norm_pos_iff.mpr hp
  rcases h with ⟨hne,t,ht,hz⟩
  rw [renorm, ι.apply_symm_apply, Submodule.coe_smul_of_tower]
  refine ⟨smul_ne_zero (by positivity) hne, t * ‖T d‖, mul_pos ht hn, ?_⟩
  rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]


theorem direction_in_cap {r : ℕ} {β : ℝ} (hb : 0 ≤ β) (hu : β < Real.pi/2)
    {D : Finset (Euc r)} (hd : D.Nonempty) (hn : ∀ d ∈ D, ‖d‖ = 1)
    (hg : Real.sin β < centeredInradius D) {c : Euc r} (hc : ‖c‖ = 1) :
    ∃ d ∈ D, ∀ a : Euc r, ‖a‖ = 1 → Real.cos β ≤ inner ℝ a c →
      inner ℝ a d ≤ -Real.cos (Real.arccos (centeredInradius D) + β) := by
  obtain ⟨d,hD,h⟩ := exists_mem_ge_centeredInradius hd (show ‖-c‖ = 1 by rw [norm_neg,hc])
  have hle : centeredInradius D ≤ 1 := h.trans
    ((real_inner_le_norm_mul_norm _ _).trans (by rw [hn d hD, norm_neg, hc, mul_one]))
  rw [real_inner_comm] at h
  exact ⟨d,hD,fun _ ha hac => (spherical_cap_margin_inner ha hc (hn d hD) hb hu hg hle hac h).1⟩

end Projection
