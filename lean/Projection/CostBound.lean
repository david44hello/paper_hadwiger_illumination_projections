-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

private theorem zero_charge_bound (r : ℕ) (hr : 2 ≤ r) :
    r + 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

private theorem positive_charge_bound (k d : ℕ) (hk : 2 ≤ 2 ^ k)
    (hd : 1 ≤ d) :
    2 ^ k + (d + 1) ≤ 2 ^ (k + d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [pow_succ]
    omega
  | succ n hn ih =>
    change 2 ^ k + (n + 1 + 1) ≤ 2 ^ ((k + n) + 1)
    rw [pow_succ]
    omega

theorem fiber_charge_bound {r k R : ℕ} (hr : 2 ≤ r) (hk : k ≤ r)
    (hzero : k = 0 → R = 1) (hpos : 0 < k → R ≤ 2^k) :
    R + (if k = r then 0 else r - k + 1) ≤ 2^r ∧
    (2^r ≤ R → k = r ∧ R = 2^r) := by
  by_cases heq : k = r
  · subst k
    have hR := hpos (by omega)
    rw [if_pos rfl, Nat.add_zero]
    exact ⟨hR, fun h => ⟨rfl, le_antisymm hR h⟩⟩
  · rw [if_neg heq]
    have hbound : R + (r - k + 1) ≤ 2 ^ r := by
      by_cases hz : k = 0
      · have hR := hzero hz
        have hb := zero_charge_bound r hr
        omega
      · have hp : 0 < k := by omega
        have hpow : 2 ≤ 2 ^ k := by
          calc
            (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hp
        have hb := positive_charge_bound k (r - k) hpow (by omega)
        rw [Nat.add_sub_of_le hk] at hb
        have hR := hpos hp
        omega
    exact ⟨hbound, fun h => by omega⟩

end Projection
