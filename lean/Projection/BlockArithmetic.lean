-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.BlockTotals
public import Projection.BlockSize

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem three_pow_bound (k : ℕ) (hk : 3 ≤ k) :
    2 * 3^k ≤ 4^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 3, pow_succ 4, ← mul_assoc]
    exact Nat.mul_le_mul ih (by decide)

private theorem two_pow_pred {h : ℕ} (hh : 0 < h) :
    (2 : ℕ)^h = 2^(h-1) * 2 := by
  rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ h by omega)]

theorem net_budget {h k : ℕ} (hk : 0 < k)
    (hh : k = 2 → 2 ≤ h) (h₃ : 3 ≤ k → 2*k ≤ h) :
    pairBudget h + (if k = 1 then 1 else 2^(h-1)) ≤ 2^h ∧
    (3 ≤ k → 3^k ≤ 2^(h-1)) ∧
    (k = 3 → k ≤ 2^(h-1)) ∧
    2^h ≤ pairBudget (h+k) ∧
    (2 ≤ k → 2^h ≤ 2^(h+k-2)) := by
  have hp (a b : ℕ) (hab : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
    pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hab
  have hb : 3 ≤ k → 3^k ≤ 2^(h-1) := by
    intro hk3
    have hbound := three_pow_bound k hk3
    have heq : (4 : ℕ)^k = 2^(2*k) := by
      rw [pow_mul]
      norm_num
    rw [heq] at hbound
    have hsize := h₃ hk3
    have hle := hbound.trans (hp (2*k) h hsize)
    rw [two_pow_pred (show 0 < h by omega)] at hle
    omega
  refine ⟨?_, hb, ?_, ?_, ?_⟩
  · by_cases hz : h = 0
    · have hn2 : k ≠ 2 := by
        intro he
        have := hh he
        omega
      have hn3 : ¬ 3 ≤ k := by
        intro hk3
        have := h₃ hk3
        omega
      have hk1 : k = 1 := by omega
      simp [pairBudget, hz, hk1]
    · have hone := hp 0 (h-1) (Nat.zero_le _)
      rw [pow_zero] at hone
      unfold pairBudget
      rw [if_neg hz, two_pow_pred (show 0 < h by omega)]
      split <;> omega
  · intro he
    have hbound := hb (by omega)
    rw [he] at hbound ⊢
    exact le_trans (by decide : (3 : ℕ) ≤ 3^3) hbound
  · unfold pairBudget
    rw [if_neg (show h+k ≠ 0 by omega)]
    exact hp _ _ (by omega)
  · intro hk2
    exact hp _ _ (by omega)

end Projection
