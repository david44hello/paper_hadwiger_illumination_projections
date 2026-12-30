-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.HarmonicFlag

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r : ℕ}

theorem phase_sum (hr : 2 ≤ r)
    (h : ∀ t : ℝ, 0 ≤ t → (∑ s : Sign r, t ^ runs s) ≤ 2*t*(1+t)^r) :
    (∑ s : Sign r, exp (-phaseWeight s / 2)) < 1 := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpos : 0 < 2 * (r : ℝ) := by linarith
  have hbase : (2 : ℝ) ≤ 2 * (r : ℝ) := by linarith
  have hdenpos : 0 < (2 * (r : ℝ)) ^ 4 := pow_pos hpos 4
  let t : ℝ := ((2 * (r : ℝ)) ^ 4)⁻¹
  have ht : 0 ≤ t := (inv_pos.mpr hdenpos).le
  have ht_exp :
      exp (-(((4 : ℕ) : ℝ) * log (2 * (r : ℝ)))) = t := by
    unfold t
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]
  have hs (s : Sign r) : exp (-phaseWeight s / 2) = t ^ runs s := by
    rw [← ht_exp, ← Real.exp_nat_mul]
    congr 1
    unfold phaseWeight splitWidth
    ring
  have hden : (16 : ℝ) ≤ (2 * (r : ℝ)) ^ 4 := by
    calc
      (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 * (r : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hbase 4
  have ht16 : t ≤ 1 / 16 := by
    unfold t
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hrden : (r : ℝ) ≤ (2 * (r : ℝ)) ^ 4 := by
    calc
      (r : ℝ) ≤ (2 * (r : ℝ)) ^ 1 := by
        rw [pow_one]
        linarith
      _ ≤ (2 * (r : ℝ)) ^ 4 :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * (r : ℝ))
          (by decide : (1 : ℕ) ≤ 4)
  have hrt : (r : ℝ) * t ≤ 1 := by
    unfold t
    rw [← div_eq_mul_inv, div_le_iff₀ hdenpos, one_mul]
    exact hrden
  have hp : (1 + t) ^ r ≤ 3 := by
    calc
      (1 + t) ^ r ≤ (exp t) ^ r :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) r
      _ = exp ((r : ℝ) * t) := by rw [Real.exp_nat_mul]
      _ ≤ exp 1 := Real.exp_le_exp.mpr hrt
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    (∑ s : Sign r, exp (-phaseWeight s / 2)) =
        ∑ s : Sign r, t ^ runs s :=
      Finset.sum_congr rfl fun s _ => hs s
    _ ≤ 2 * t * (1 + t) ^ r := h t ht
    _ ≤ 2 * t * 3 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ < 1 := by linarith

theorem width_ge (hr : 2 ≤ r) : 1 ≤ splitWidth r := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpos : 0 < 2 * (r : ℝ) := by linarith
  have hi : (2 * (r : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  unfold splitWidth
  linarith

end Projection
