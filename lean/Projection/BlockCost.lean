-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem block_cost {k : ℕ} (hk : 0 < k)
    (c a : Fin k → ℝ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i, 0 ≤ a i) (h : ∑ i, a i ^ 2 = 1) :
    ∃ i, (Real.sqrt (∑ j, (c j ^ 2)⁻¹))⁻¹ ≤ c i * a i := by
  let S : ℝ := ∑ j, (c j ^ 2)⁻¹
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hS : 0 < S := by
    dsimp only [S]
    exact Finset.sum_pos (fun i _ => inv_pos.mpr (pow_pos (hc i) 2)) hne
  by_contra! hlt
  have hterm (i : Fin k) : a i ^ 2 < (c i ^ 2)⁻¹ * S⁻¹ := by
    have hi : c i * a i < (Real.sqrt S)⁻¹ := hlt i
    have hsq : (c i * a i) ^ 2 < ((Real.sqrt S)⁻¹) ^ 2 :=
      pow_lt_pow_left₀ hi (mul_nonneg (hc i).le (ha i)) (by decide)
    rw [mul_pow, inv_pow, Real.sq_sqrt hS.le] at hsq
    calc
      a i ^ 2 = (c i ^ 2)⁻¹ * (c i ^ 2 * a i ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_pos (hc i) 2).ne', one_mul]
      _ < (c i ^ 2)⁻¹ * S⁻¹ :=
        mul_lt_mul_of_pos_left hsq (inv_pos.mpr (pow_pos (hc i) 2))
  have hsum : ∑ i, a i ^ 2 < ∑ i, (c i ^ 2)⁻¹ * S⁻¹ :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ => hterm i)
  rw [h, ← Finset.sum_mul] at hsum
  change (1 : ℝ) < S * S⁻¹ at hsum
  rw [mul_inv_cancel₀ hS.ne'] at hsum
  exact (lt_irrefl _) hsum

theorem two_cost {h : ℕ} (hh : 3 ≤ h) :
    (Real.cos (Real.pi / 2^h) ^ 2)⁻¹ < 2 := by
  have hp : (4 : ℝ) < 2 ^ h := by
    calc
      (4 : ℝ) < 2 ^ (3 : ℕ) := by norm_num
      _ ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hh
  have ha : 0 < Real.pi / 2 ^ h :=
    div_pos Real.pi_pos (by positivity)
  have hb : Real.pi / 2 ^ h < Real.pi / 4 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) hp
  have hc : Real.cos (Real.pi / 4) < Real.cos (Real.pi / 2 ^ h) :=
    Real.strictAntiOn_cos
      ⟨ha.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hb
  rw [Real.cos_pi_div_four] at hc
  have hs : (Real.sqrt 2 / 2) ^ 2 < Real.cos (Real.pi / 2 ^ h) ^ 2 :=
    pow_lt_pow_left₀ hc (by positivity) (by decide)
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
  have hhalf : (1 : ℝ) / 2 < Real.cos (Real.pi / 2 ^ h) ^ 2 := by
    linarith only [hs]
  have hpos : 0 < Real.cos (Real.pi / 2 ^ h) ^ 2 := by
    linarith only [hhalf]
  rw [← one_div, div_lt_iff₀ hpos]
  linarith only [hhalf]

end Projection
