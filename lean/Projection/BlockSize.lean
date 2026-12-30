-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Blocks

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

theorem step_size {h d : ℕ} (hd : 2 ≤ d) (hr : 4 ≤ h+d)
    (hgood : h ≠ 1 ∨ 3 ≤ d) :
    let k := nextBlock h d
    0 < k ∧ k ≤ d ∧ (k = d ∨ 2 ≤ d-k) ∧
      (k = d → 2 ≤ k) ∧ (k = 2 → 2 ≤ h) ∧
      (3 ≤ k → 2*k ≤ h) ∧
      (2 ≤ h → 3 ≤ d-k → h ≤ 3*k) ∧
      (h+k ≠ 1 ∨ 3 ≤ d-k) := by
  unfold nextBlock
  simp only [min_def]
  split_ifs <;> omega

theorem price_bounds {h k : ℕ} (hk : 1 ≤ k) (hh : k = 2 → 2 ≤ h) :
    0 < blockPrice h k ∧ blockPrice h k ≤ k ∧ blockPrice h k ≤ 4 ∧
    (k = 2 → 3 ≤ h → blockPrice h k < k) := by
  by_cases hk2 : k = 2
  · subst k
    have hh2 : 2 ≤ h := hh rfl
    by_cases he : h = 2
    · subst h
      have hp : blockPrice 2 2 = 2 := by
        rw [blockPrice, if_pos rfl,
          show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num,
          Real.cos_pi_div_four, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      norm_num [hp]
    · have hh3 : 3 ≤ h := by omega
      have hpow : (2 : ℝ) < 2 ^ h := by
        calc
          (2 : ℝ) = 2 ^ (1 : ℕ) := (pow_one _).symm
          _ < 2 ^ h := pow_lt_pow_right₀ (by norm_num) (by omega)
      have hc : 0 < Real.cos (Real.pi / 2 ^ h) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor
        · have hpos : 0 < Real.pi / (2 : ℝ) ^ h := by positivity
          linarith [Real.pi_pos]
        · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hpow
      have hlt := two_cost hh3
      rw [blockPrice, if_pos rfl, Nat.cast_ofNat]
      exact ⟨inv_pos.mpr (pow_pos hc _), hlt.le,
        hlt.le.trans (by norm_num), fun _ _ => hlt⟩
  · rw [blockPrice, if_neg hk2]
    have hkpos : 0 < (k : ℝ) := by
      exact_mod_cast (show 0 < k by omega)
    exact ⟨lt_min hkpos (by norm_num), min_le_left _ _, min_le_right _ _,
      fun he _ => (hk2 he).elim⟩

end Projection
