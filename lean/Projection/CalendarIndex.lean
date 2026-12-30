-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projection.Schedule
public import Projection.StageOrder
public import Projection.CutBinomial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace Projection

variable {r q N k : ℕ} {A : Forms r} {P : Module.End ℝ (Eucl r)}

private lemma calendar_pow_upper (r : ℕ) :
    r < 2 ^ (Nat.log 2 r + 1) := by
  apply Nat.lt_pow_succ_log_self <;> norm_num

private lemma calendar_log_lower {r n : ℕ} (hr : 2 ^ n ≤ r) :
    n ≤ Nat.log 2 r := by
  by_contra! hn
  have hp : 2 ^ (Nat.log 2 r + 1) ≤ (2 : ℕ) ^ n :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt_of_ge hr) ((calendar_pow_upper r).trans_le hp)

theorem calendar_index :
    ∀ᶠ r : ℕ in atTop, 256 * 2^(Nat.log 2 r - 8) ≤ r ∧
        r < 512 * 2^(Nat.log 2 r - 8) := by
  filter_upwards [eventually_ge_atTop (256 : ℕ)] with r hr
  have hlog : 8 ≤ Nat.log 2 r :=
    calendar_log_lower (n := 8) (by norm_num; exact hr)
  constructor
  · calc
      256 * 2 ^ (Nat.log 2 r - 8) =
          2 ^ (8 + (Nat.log 2 r - 8)) := by
            rw [pow_add, show (2 : ℕ) ^ 8 = 256 by norm_num]
      _ = 2 ^ Nat.log 2 r := by
            rw [show 8 + (Nat.log 2 r - 8) = Nat.log 2 r by omega]
      _ ≤ r := by
            apply Nat.pow_log_le_self 2
            omega
  · calc
      r < 2 ^ (Nat.log 2 r + 1) := calendar_pow_upper r
      _ = 2 ^ (9 + (Nat.log 2 r - 8)) := by
            rw [show 9 + (Nat.log 2 r - 8) = Nat.log 2 r + 1 by omega]
      _ = 512 * 2 ^ (Nat.log 2 r - 8) := by
            rw [pow_add, show (2 : ℕ) ^ 9 = 512 by norm_num]

theorem calendar_tends : Tendsto (fun r : ℕ => Nat.log 2 r - 8) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ (b + 8))] with r hr
  have hlog : b + 8 ≤ Nat.log 2 r := calendar_log_lower hr
  change b ≤ Nat.log 2 r - 8
  omega

end Projection
