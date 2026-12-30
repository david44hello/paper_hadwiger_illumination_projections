-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.DyadicLayers
public import Projection.FindSlice
public import Projection.BlockPlacement

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma vector_hits_factor_nonneg (hk : 1 ≤ k) :
    0 ≤ 1 - ((k : ℝ)⁻¹)^2 / 2 := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk'
  have hi : (k : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div]
    apply (div_le_iff₀ hkpos).2
    simpa only [one_mul] using hk'
  have hs : ((k : ℝ)⁻¹)^2 ≤ (1 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hi 2
  linarith only [hs]

private lemma vector_hits_inner {y b : Eucl q}
    (hy : ‖y‖ = 1) (hb : ‖b‖ = 1)
    (hd : ‖y - b‖ ≤ (k : ℝ)⁻¹) :
    1 - ((k : ℝ)⁻¹)^2 / 2 ≤ ⟪b,y⟫ := by
  rw [norm_sub_rev] at hd
  have hs := pow_le_pow_left₀ (norm_nonneg (b - y)) hd 2
  rw [norm_sub_sq_real, hb, hy] at hs
  linarith only [hs]

theorem vector_hits (hk : 1 ≤ k) {B : Finset (Eucl q)}
    (hm : ∀ y : Eucl q, ‖y‖ = 1 → ∃ b ∈ B, ‖y - b‖ ≤ (k:ℝ)⁻¹)
    (hu : ∀ b ∈ B, ‖b‖ = 1)
    {c : Eucl q} {R : ℝ} (hR : 0 ≤ R) (h : ∀ b ∈ B, ⟪b,c⟫ ≤ R) :
    (1-((k:ℝ)⁻¹)^2/2)^2 * ‖c‖^2 ≤ R^2 := by
  by_cases hc : c = 0
  · simpa [hc] using pow_nonneg hR 2
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let y : Eucl q := ‖c‖⁻¹ • c
  have hy : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos),
      inv_mul_cancel₀ hcpos.ne']
  have hcy : ‖c‖ • y = c := by
    dsimp [y]
    rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  obtain ⟨b, hb, hd⟩ := hm y hy
  have hi := vector_hits_inner hy (hu b hb) hd
  have hbound : (1 - ((k : ℝ)⁻¹)^2 / 2) * ‖c‖ ≤ R := by
    calc
      (1 - ((k : ℝ)⁻¹)^2 / 2) * ‖c‖
          ≤ ⟪b,y⟫ * ‖c‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg c)
      _ = ⟪b, ‖c‖ • y⟫ := by
        conv_rhs => rw [inner_smul_right]
        exact mul_comm _ _
      _ = ⟪b,c⟫ := by rw [hcy]
      _ ≤ R := h b hb
  rw [← mul_pow]
  exact pow_le_pow_left₀
    (mul_nonneg (vector_hits_factor_nonneg hk) (norm_nonneg c)) hbound 2

end Projection
